-- Prove2me | Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
-- name    : BorderMachine433D01
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T16:00:51.889303+00:00
-- url     : https://prove2.me/theorems/e4fadb4a-c54b-524a-b99c-609f2aa8f6a9
-- title:
--   Word, tape and address operations for the site processor
-- statement:
--   The machine represents a site computation by fixed-width words, a bounded tape, and address and sorting operations. These types and structural lemmas describe how an encoded operation changes the tape and how the circuit records its values. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellAddressEvaluator.lean

import Mathlib
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
-- OAI.Computability.VPVNP.RAMSortRouting
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]

/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

/-- A high bit changes the site and leaves every within-site offset unchanged. -/
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]

/-- The partner of a lower-half index lies at the same offset in the upper half. -/
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))

/-- The reverse comparison sends the upper-half index back to its lower-half mate. -/
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortNetwork
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- Equality of blocks can be checked separately on each half. -/
theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]

variable {α : Type*} [LinearOrder α]

section Map

variable {β : Type*} [LinearOrder β]

omit [LinearOrder α] [LinearOrder β] in
theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl

/-- Thresholding commutes with every comparator, and hence with a full merge. -/
theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]

/-- A monotone map can be pushed from the output to the input of the network. -/
theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl

end Map

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMBuckets
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBuckets

variable {Call : Type*}

/-- Cost of a contiguous sequence of calls. -/
def cost (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => (1 + probes a) + cost probes xs

@[simp] theorem cost_append (probes : Call → ℕ) (xs ys : List Call) :
    cost probes (xs ++ ys) = cost probes xs + cost probes ys := by
  induction xs with
  | nil => simp [cost]
  | cons a xs ih => simp [cost, ih, Nat.add_assoc]

@[simp] theorem cost_eq_zero_iff (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = 0 ↔ xs = [] := by
  cases xs <;> simp [cost]

/-- All calls start before the boundary, including a last call that may finish
on or beyond the boundary. -/
def StartsBefore (probes : Call → ℕ) (boundary : ℕ) : ℕ → List Call → Prop
  | _, [] => True
  | start, a :: xs =>
    start < boundary ∧ StartsBefore probes boundary (start + (1 + probes a)) xs

/-- Split immediately before the first call that starts on or beyond the boundary. -/
def split (probes : Call → ℕ) (boundary : ℕ) : ℕ → List Call → List Call × List Call
  | _, [] => ([], [])
  | start, a :: xs =>
    if start < boundary then
      let rest := split probes boundary (start + (1 + probes a)) xs
      (a :: rest.1, rest.2)
    else ([], a :: xs)

/-- Starting with site `v`, run the successive start-cost cutoffs. Sites after a
halt receive empty lists. -/
def partition (probes : Call → ℕ) (H : ℕ) : ℕ → ℕ → ℕ → List Call → List (List Call)
  | _, 0, _, _ => []
  | v, sites + 1, start, xs =>
    let parts := split probes ((v + 1) * H) start xs
    parts.1 :: partition probes H (v + 1) sites (start + cost probes parts.1) parts.2

@[simp] theorem length_partition (probes : Call → ℕ) (H v sites start : ℕ) (xs : List Call) :
    (partition probes H v sites start xs).length = sites := by
  induction sites generalizing v start xs with
  | zero => rfl
  | succ k ih => simp [partition, ih]

/-- One record is emitted per probe, independently of its kind and value. -/
def probeCount (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => probes a + probeCount probes xs

theorem cost_eq_length_add_probes (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = xs.length + probeCount probes xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cost, ih, List.length_cons, probeCount]; omega

end RAMBuckets

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMChain
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- The persistent state after a sequence of reports, given by the last report's result or the
incoming state for an empty sequence. -/
def endState : Option (Word w) → List (Report w) → Option (Word w)
  | s, [] => s
  | _, r :: rest => endState r.result rest

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMMemory
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

variable {Word : Type*}

/-- Initialization precedes every probe. Probes are ordered by the starting
cost of their call and their ordinal within that call. -/
def Record.timestamp (r : Record Word) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (if r.kind = .init then 0 else 1, toLex (r.startCost, r.ordinal))

/-- The order of events in the RAM computation. -/
def Chronological (records : List (Record Word)) : Prop :=
  records.Pairwise fun x y => x.timestamp < y.timestamp

/-- Strict order of the nonempty keys in the sorted probe array. -/
def AddressSorted (records : List (Record Word)) : Prop :=
  records.Pairwise fun x y => x.address < y.address ∨
    x.address = y.address ∧ x.timestamp < y.timestamp

/-- Execute one probe. A read does not modify memory. -/
def afterRecord (mem : ℕ → Word) (r : Record Word) : ℕ → Word :=
  fun a => if r.kind = .read then mem a else Function.update mem r.address r.value a

/-- Correctness of the claimed read values under ordinary sequential RAM
execution from the given memory. Writes may overwrite any previous value. -/
def ReadsCorrect (mem : ℕ → Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = mem r.address) ∧
      ReadsCorrect (afterRecord mem r) rs

variable [Zero Word]

/-- Previous value if the previous record addresses this cell, and zero
otherwise. This needs only the predecessor site's last record at a block edge. -/
def previousValue (previous : Option (Record Word)) (address : ℕ) : Word :=
  match previous with
  | none => 0
  | some r => if r.address = address then r.value else 0

/-- The local predecessor test on all reads of one block. -/
def PredecessorCheck (previous : Option (Record Word)) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = previousValue previous r.address) ∧
      PredecessorCheck (some r) rs

def atAddress (a : ℕ) (records : List (Record Word)) :=
  records.filter fun r => r.address == a

def cellCheck (v : Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = v) ∧
      cellCheck (if r.kind = .read then v else r.value) rs

omit [Zero Word] in
theorem readsCorrect_iff_cells (mem : ℕ → Word) (records : List (Record Word)) :
    ReadsCorrect mem records ↔ ∀ a, cellCheck (mem a) (atAddress a records) := by
  induction records generalizing mem with
  | nil => simp [ReadsCorrect, atAddress, cellCheck]
  | cons r rs ih =>
    rw [ReadsCorrect, ih]
    have hsame : afterRecord mem r r.address =
        if r.kind = .read then mem r.address else r.value := by
      split <;> simp_all [afterRecord]
    have hother (a : ℕ) (ha : r.address ≠ a) : afterRecord mem r a = mem a := by
      simp [afterRecord, Function.update_of_ne ha.symm]
    constructor
    · rintro ⟨hread, htail⟩ a
      by_cases ha : r.address = a
      · subst a
        simpa [atAddress, cellCheck, hsame] using And.intro hread (htail r.address)
      · simpa [atAddress, ha, hother a ha] using htail a
    · intro hall
      have h := hall r.address
      simp [atAddress, cellCheck] at h
      refine ⟨h.1, fun a => ?_⟩
      by_cases ha : r.address = a
      · subst a
        simpa [hsame, atAddress] using h.2
      · simpa [atAddress, ha, hother a ha] using hall a

omit [Zero Word] in
/-- Sorting groups each address while preserving its complete probe history,
including intermediate reads. Strict timestamps prevent tie ambiguities. -/
theorem address_histories_eq {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (hc : Chronological chron) (hs : AddressSorted sorted) (a : ℕ) :
    atAddress a chron = atAddress a sorted := by
  let p := fun (r : Record Word) => r.address == a
  have hchron := hc.filter p
  have hsorted := hs.filter p
  have htime : (sorted.filter p).Pairwise fun x y => x.timestamp < y.timestamp := by
    apply hsorted.imp_of_mem
    intro x y hx hy hxy
    have hxa : x.address = a := by simpa [p] using (List.mem_filter.mp hx).2
    have hya : y.address = a := by simpa [p] using (List.mem_filter.mp hy).2
    simpa [hxa, hya] using hxy
  exact (hp.filter p).eq_of_pairwise (fun _ _ _ _ hxy hyx => (lt_asymm hxy hyx).elim)
    hchron htime

theorem predecessorCheck_iff_sorted {previous : Option (Record Word)}
    {mem : ℕ → Word} {sorted : List (Record Word)} (hs : AddressSorted sorted)
    (hp : ∀ p ∈ previous, ∀ r ∈ sorted, p.address ≤ r.address)
    (hm : ∀ r ∈ sorted, mem r.address = previousValue previous r.address) :
    PredecessorCheck previous sorted ↔ ReadsCorrect mem sorted := by
  induction sorted generalizing previous mem with
  | nil => simp [PredecessorCheck, ReadsCorrect]
  | cons r rs ih =>
    obtain ⟨hr, htail⟩ := List.pairwise_cons.mp hs
    have hle (s : Record Word) (hsr : s ∈ rs) : r.address ≤ s.address :=
      (hr s hsr).elim le_of_lt (fun h => h.1.le)
    rw [PredecessorCheck, ReadsCorrect, hm r (List.mem_cons_self ..)]
    apply and_congr_right
    intro hread
    apply ih htail
    · simpa using hle
    · intro s hsr
      by_cases heq : r.address = s.address
      · rw [← heq]
        simp only [previousValue, afterRecord]
        by_cases hk : r.kind = .read
        · simpa [hk, hm r (List.mem_cons_self ..)] using (hread hk).symm
        · simp [hk]
      · have hzero : previousValue previous s.address = 0 := by
          cases previous with
          | none => rfl
          | some p =>
            have hpr := hp p (by simp) r (List.mem_cons_self ..)
            have hps : p.address ≠ s.address :=
              (lt_of_le_of_lt hpr (lt_of_le_of_ne (hle s hsr) heq)).ne
            simp [previousValue, hps]
        simp [afterRecord, Function.update_of_ne (Ne.symm heq), previousValue, heq,
          (hm s (List.mem_cons_of_mem _ hsr)).trans hzero]

/-- The neighboring-record tests on the actual sorted permutation accept
exactly the chronological histories whose read answers are correct. -/
theorem predecessorCheck_iff_readsCorrect {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (hc : Chronological chron) (hs : AddressSorted sorted) :
    PredecessorCheck none sorted ↔ ReadsCorrect (fun _ => 0) chron := by
  rw [predecessorCheck_iff_sorted (mem := fun _ => 0) hs (by simp) (by simp [previousValue])]
  rw [readsCorrect_iff_cells, readsCorrect_iff_cells]
  exact forall_congr' fun a => by rw [address_histories_eq hp hc hs a]

/-- External memory with the supplied header words below `S` and zero at every higher address. -/
def initialMemory (S : ℕ) (header : ℕ → Word) (a : ℕ) : Word :=
  if a < S then header a else 0

/-- The nonempty key has four components: address, initialization priority,
starting cost, and ordinal. A padding record is larger than every such key. -/
def paddedKey : Option (Record Word) → WithTop (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))))
  | none => ⊤
  | some r => ↑(toLex (r.address, r.timestamp))

omit [Zero Word] in
theorem addressSorted_of_padded_sort {chron : List (Record Word)}
    {sorted : List (Option (Record Word))} (hp : chron.Perm (sorted.filterMap id))
    (hc : Chronological chron) (hs : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) :
    AddressSorted (sorted.filterMap id) := by
  have hle : (sorted.filterMap id).Pairwise fun x y =>
      x.address < y.address ∨ x.address = y.address ∧ x.timestamp ≤ y.timestamp := by
    apply hs.filterMap id
    intro x y h s hx t hy
    change x = some s at hx
    change y = some t at hy
    subst x
    subst y
    simpa [paddedKey, Prod.Lex.toLex_le_toLex] using h
  have hn : (chron.map Record.timestamp).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (hc.imp fun h => h.ne))
  have hn' := (hp.map Record.timestamp).nodup_iff.mp hn
  have hne := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hn')
  exact (hle.and hne).imp fun ⟨hord, hd⟩ => hord.imp_right fun ⟨ha, ht⟩ =>
    ⟨ha, lt_of_le_of_ne ht hd⟩

/-- The site validator scans its physical slots, including empties. Its
incoming predecessor field is the final physical slot of the preceding site. -/
def PaddedCheck (previous : Option (Record Word)) : List (Option (Record Word)) → Prop
  | [] => True
  | none :: rs => PaddedCheck none rs
  | some r :: rs => (r.kind = .read → r.value = previousValue previous r.address) ∧
      PaddedCheck (some r) rs

theorem paddedCheck_append (previous : Option (Record Word))
    (xs ys : List (Option (Record Word))) :
    PaddedCheck previous (xs ++ ys) ↔
      PaddedCheck previous xs ∧ PaddedCheck (xs.getLast?.getD previous) ys := by
  induction xs generalizing previous with
  | nil => simp [PaddedCheck]
  | cons r rs ih =>
    cases r with
    | none =>
      rw [List.cons_append, PaddedCheck, PaddedCheck, ih]
      simp [List.getLast?_cons]
    | some r =>
      rw [List.cons_append, PaddedCheck, PaddedCheck, ih]
      simp [List.getLast?_cons, and_assoc]

/-- In a sorted array a padding record cannot interrupt an address history. -/
theorem paddedCheck_iff_filter {sorted : List (Option (Record Word))}
    (hs : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) (previous : Option (Record Word)) :
    PaddedCheck previous sorted ↔ PredecessorCheck previous (sorted.filterMap id) := by
  induction sorted generalizing previous with
  | nil => simp [PaddedCheck, PredecessorCheck]
  | cons r rs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    cases r with
    | none =>
      have hempty : rs.filterMap id = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hx
        change r = some x at he
        subst r
        simpa [paddedKey] using hh _ hr
      rw [PaddedCheck, ih ht none, List.filterMap_cons_none (by rfl), hempty]
      rfl
    | some r => simp [PaddedCheck, PredecessorCheck, ih ht]

end RAMMemory

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMBoundary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open RAMMemory

variable {S B : ℕ} {Word : Type*}

/-- Each interior successor edge has one shared last-record field. -/
abbrev Sends (S : ℕ) (Word : Type*) := Fin (S - 1) → Option (Record Word)

/-- Physical slots in site-major order. -/
def flat (blocks : Fin S → Fin B → Option (Record Word)) : List (Option (Record Word)) :=
  (List.ofFn fun v ↦ List.ofFn (blocks v)).flatten

/-- Last slot of a nonempty block, including its padding if present. -/
def lastSlot (hB : 0 < B) (block : Fin B → Option (Record Word)) : Option (Record Word) :=
  block ⟨B - 1, by omega⟩

/-- The fields prescribed by the final sorted blocks. -/
def actual (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word)) : Sends S Word :=
  fun i ↦ lastSlot hB (blocks ⟨i.val, by have := i.isLt; omega⟩)

/-- The physical send at the final site is clamped. -/
def outgoing (sent : Sends S Word) (v : Fin S) : Option (Record Word) :=
  if h : v.val + 1 < S then sent ⟨v.val, by omega⟩ else none

def receiveFrom (initial : Option (Record Word)) (sent : Sends S Word) :
    Fin S → Option (Record Word)
  | ⟨0, _⟩ => initial
  | ⟨i + 1, _⟩ => sent ⟨i, by omega⟩

/-- An incoming field is the preceding site's shared send. The first receive
has the clamped value, so a read with no preceding write must return zero. -/
def receive (sent : Sends S Word) (v : Fin S) : Option (Record Word) :=
  receiveFrom none sent v

@[simp] theorem receive_first (sent : Sends (S + 1) Word) : receive sent 0 = none := rfl

@[simp] theorem outgoing_last (sent : Sends (S + 1) Word) :
    outgoing sent (Fin.last S) = none := by simp [outgoing]

variable [Zero Word]

/-- The validator checks each read using its incoming field and, when a successor
exists, checks its outgoing field against its own final physical slot. -/
def checkAt (hB : 0 < B) (sent : Sends S Word) (v : Fin S)
    (block : Fin B → Option (Record Word)) : Prop :=
  PaddedCheck (receive sent v) (List.ofFn block) ∧
    (v.val + 1 < S → outgoing sent v = lastSlot hB block)

/-- Apply the one-site validator to the corresponding block of the sorted array. -/
def checks (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (sent : Sends S Word) (v : Fin S) : Prop := checkAt hB sent v (blocks v)

omit [Zero Word] in
theorem block_last (hB : 0 < B) (block : Fin B → Option (Record Word)) :
    (List.ofFn block).getLast? = some (lastSlot hB block) := by
  have hne : List.ofFn block ≠ [] := mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)
  rw [List.getLast?_eq_some_getLast hne, List.getLast_ofFn]
  rfl

theorem paddedCheck_flat_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (previous : Option (Record Word)) :
    PaddedCheck previous (flat blocks) ↔
      ∀ v, PaddedCheck (receiveFrom previous (actual hB blocks) v) (List.ofFn (blocks v)) := by
  induction S generalizing previous with
  | zero => simp [flat, PaddedCheck]
  | succ S ih =>
    let rest := fun v : Fin S ↦ blocks v.succ
    have hflat : flat blocks = List.ofFn (blocks 0) ++ flat rest := by
      unfold flat
      rw [List.ofFn_succ, List.flatten_cons]
    rw [hflat, paddedCheck_append, block_last hB, Option.getD_some, ih rest, Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
    have hreceive : receiveFrom (lastSlot hB (blocks 0)) (actual hB rest) v =
        receiveFrom previous (actual hB blocks) v.succ := by
      rcases v with ⟨i, hi⟩
      cases i <;> rfl
    rw [hreceive]

/-- The outgoing checks force the complete assignment of interior fields.
The remaining site checks are equivalent to one scan of the physical array. -/
theorem checks_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (sent : Sends S Word) :
    (∀ v, checks hB blocks sent v) ↔ PaddedCheck none (flat blocks) ∧ sent = actual hB blocks := by
  constructor
  · intro hv
    have he : sent = actual hB blocks := by
      funext i
      have hi : i.val + 1 < S := by have := i.isLt; omega
      let v : Fin S := ⟨i.val, by omega⟩
      simpa only [v, outgoing, hi, dite_eq_left, actual] using (hv v).2 hi
    subst sent
    exact ⟨(paddedCheck_flat_iff hB blocks none).mpr (fun v ↦ (hv v).1), rfl⟩
  · rintro ⟨hp, rfl⟩ v
    refine ⟨(paddedCheck_flat_iff hB blocks none).mp hp v, fun hv ↦ ?_⟩
    simp [outgoing, hv, actual]

end RAMBoundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMRecords
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- The number of external word probes made by the events. -/
def countProbes : List (Event w) → ℕ
  | [] => 0
  | .read _ _ :: es | .write _ _ :: es => 1 + countProbes es
  | _ :: es => countProbes es

/-- Number of external read and write events in this call report. -/
def Report.probes (r : Report w) : ℕ := countProbes r.events

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMRecordOrder
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

variable {Word : Type*}

/-- Tie-breaking rank of an initialization, read, or write in the sort order, numbered zero,
one, and two respectively. -/
def Kind.code : Kind → ℕ
  | .init => 0
  | .read => 1
  | .write => 2

theorem kind_code_injective : Function.Injective Kind.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [Kind.code]

/-- Physical record with the network's deterministic total order. -/
structure OrderedSlot (Word : Type*) where
  /-- Optional memory record at a sorting wire, with the empty option representing a padding
  slot. -/
  record : Option (Record Word)

/-- Lexicographic sorting key for an occupied slot, using address and timestamp followed by
kind rank and value. Padding sorts above every record. -/
def OrderedSlot.code (s : OrderedSlot Word) :
    WithTop (Lex (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))) × Lex (ℕ × Word))) :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.timestamp), toLex (Kind.code r.kind, r.value)))

theorem slot_code_injective : Function.Injective (@OrderedSlot.code Word) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases a with
  | none =>
    cases b <;> simp_all [OrderedSlot.code]
  | some r =>
    cases b with
    | none => simp [OrderedSlot.code] at h
    | some s =>
      simp [OrderedSlot.code, Record.timestamp] at h
      obtain ⟨⟨ha, _, hc, hj⟩, hk, hv⟩ := h
      have he := kind_code_injective hk
      cases r
      cases s
      simp_all

instance [LinearOrder Word] : LinearOrder (OrderedSlot Word) :=
  LinearOrder.lift' OrderedSlot.code slot_code_injective

/-- Every ascending comparator output is ascending in the paper's primary
key even when a tie required consulting the remaining fields. -/
theorem paddedKey_mono [LinearOrder Word] : Monotone (fun s : OrderedSlot Word => paddedKey s.record) := by
  rintro ⟨a⟩ ⟨b⟩ h
  change OrderedSlot.code ⟨a⟩ ≤ OrderedSlot.code ⟨b⟩ at h
  cases a with
  | none =>
    cases b <;> simp_all [OrderedSlot.code, paddedKey]
  | some r =>
    cases b with
    | none => simp [paddedKey]
    | some s =>
      simp only [OrderedSlot.code, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex] at h
      simpa [paddedKey] using h.elim le_of_lt (fun e => e.1.le)

end RAMMemory

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeCeilLogCost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

/-- Count the unary scan, pair emission, fixed output and return transfer. -/
def roundCost (B n : ℕ) : ℕ := n + 3 * ((n + 1) / 2) + B + 3

/-- The stopping tests take one instruction on an empty tally and two on a singleton. -/
def cost (B n : ℕ) : ℕ :=
  if _h : 2 ≤ n then roundCost B n + cost B ((n + 1) / 2) else n + 1
termination_by n
decreasing_by omega

@[simp] theorem cost_zero (B : ℕ) : cost B 0 = 1 := by rw [cost, dite_eq_right (by decide)]

@[simp] theorem cost_one (B : ℕ) : cost B 1 = 2 := by rw [cost, dite_eq_right (by decide)]

theorem cost_step (B : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    cost B n = roundCost B n + cost B ((n + 1) / 2) := by
  rw [cost, dite_eq_left hn]

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMLayout
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

/-- Number of cross-site layers for `2^d` sites. -/
def layerCount (d : ℕ) : ℕ := (d + 1).choose 2

theorem layerCount_succ (d : ℕ) : layerCount (d + 1) = layerCount d + (d + 1) := by
  rw [layerCount, Nat.choose_succ_succ (d + 1) 1, Nat.choose_one_right, Nat.add_comm]
  rfl

/-- In phase `h + phase + 1` of an array with `2^h` positions per site,
the cross-site strides decrease from `2^(h+phase)` to `2^h`. -/
@[ext] structure Layer (d : ℕ) where
  /-- Zero-based phase of the cross-site sorting network, below the number of site-index bits. -/
  phase : ℕ
  /-- Zero-based step in a sorting phase, ranging from zero through the phase number in
  decreasing stride order. -/
  step : ℕ
  phase_lt : phase < d
  step_le : step ≤ phase
  deriving DecidableEq

variable {d : ℕ}

/-- Site-index bit flipped to find the partner at this layer, equal to the phase number minus
its step. -/
def Layer.siteBit (s : Layer d) : ℕ := s.phase - s.step

theorem Layer.siteBit_lt (s : Layer d) : s.siteBit < d :=
  lt_of_le_of_lt (Nat.sub_le _ _) s.phase_lt

/-- Translate a cross-site layer to its ordinal among all exchanges. -/
def Layer.ordinal (s : Layer d) : Fin (layerCount d) :=
  ⟨layerCount s.phase + s.step, by
    have h := Nat.choose_le_choose 2 (Nat.succ_le_succ s.phase_lt)
    change layerCount (s.phase + 1) ≤ layerCount d at h
    rw [layerCount_succ] at h
    have := s.step_le
    omega⟩

/-- Decode a layer ordinal by comparing against one triangular prefix per phase. -/
def layerAt : (d : ℕ) → Fin (layerCount d) → Layer d
  | 0, i => Fin.elim0 i
  | d + 1, i =>
    if h : i.val < layerCount d then
      let s := layerAt d ⟨i.val, h⟩
      ⟨s.phase, s.step, Nat.lt_succ_of_lt s.phase_lt, s.step_le⟩
    else
      ⟨d, i.val - layerCount d, Nat.lt_succ_self _, by
        have hbound := i.isLt
        have := layerCount_succ d
        omega⟩

theorem ordinal_layerAt (i : Fin (layerCount d)) : (layerAt d i).ordinal = i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    apply Fin.ext
    simp only [Layer.ordinal, layerAt]
    split
    · exact congrArg Fin.val (ih _)
    · change layerCount d + (i.val - layerCount d) = i.val
      omega

theorem Layer.ordinal_injective : Function.Injective (Layer.ordinal (d := d)) := by
  intro a b hab
  have hn := congrArg Fin.val hab
  change layerCount a.phase + a.step = layerCount b.phase + b.step at hn
  have upper (s : Layer d) : layerCount s.phase + s.step < layerCount (s.phase + 1) := by
    rw [layerCount_succ]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le s.step_le) _
  have mono : Monotone layerCount := fun _ _ h ↦ Nat.choose_le_choose 2 (Nat.succ_le_succ h)
  have hp : a.phase = b.phase := by
    rcases lt_trichotomy a.phase b.phase with h | h | h
    · have : layerCount (a.phase + 1) ≤ layerCount b.phase := mono h
      have := upper a
      omega
    · exact h
    · have : layerCount (b.phase + 1) ≤ layerCount a.phase := mono h
      have := upper b
      omega
  exact Layer.ext hp (by rw [hp] at hn; omega)

/-- Bijection between physical sorting layers and their consecutive field numbers. -/
def layerEquiv (d : ℕ) : Layer d ≃ Fin (layerCount d) where
  toFun := Layer.ordinal
  invFun := layerAt d
  left_inv s := Layer.ordinal_injective (ordinal_layerAt s.ordinal)
  right_inv := ordinal_layerAt

/-- One block in a sorting direction contains five words per padded record. -/
def blockBits (H w : ℕ) : ℕ := 4 * H * 5 * w

/-- Successor fields carry status, cost, state, and one final five-word record.
The direction is zero for send and one for receive. -/
abbrev Slot (d H w : ℕ) :=
  (Fin 2 × Fin (8 * w)) ⊕ (Layer d × (Fin 2 × Fin (blockBits H w)))

/-- Number of incident bits at one site, counting both successor fields and a send and receive
block at every cross-site sorting layer. -/
def width (d H w : ℕ) : ℕ := 2 * (8 * w) + layerCount d * (2 * blockBits H w)

/-- Equation (10.1), with `d = log₂ S`. Both endpoints reserve both successor fields. -/
theorem width_eq (d H w : ℕ) :
    width d H w = 16 * w + 40 * H * w * (d + 1).choose 2 := by
  unfold width blockBits layerCount
  ring

/-- A contiguous, invertible bit address: the two successor fields precede the
send/receive field pair for each sorting layer in chronological order. -/
def offset (d H w : ℕ) : Slot d H w ≃ Fin (width d H w) :=
  (finProdFinEquiv.sumCongr
    (((layerEquiv d).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

variable {H w : ℕ}

/-- The common partner of all records sent by a site at this layer. -/
def Layer.partner (s : Layer d) (v : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨RAMSort.partner s.siteBit v.val, RAMSort.partner_lt v.isLt s.siteBit_lt⟩

@[simp] theorem Layer.partner_partner (s : Layer d) (v : Fin (2 ^ d)) :
    s.partner (s.partner v) = v :=
  Fin.ext (RAMSort.partner_partner _ _)

/-- The missing successor send at the last site and receive at the first site
are represented by `none`. All other bits have one peer with opposite direction. -/
def peer (v : Fin (2 ^ d)) : Slot d H w → Option (Fin (2 ^ d) × Slot d H w)
  | .inl (dir, j) =>
    if dir = 0 then
      if h : v.val + 1 < 2 ^ d then some (⟨v.val + 1, h⟩, .inl (1, j)) else none
    else
      if h : 0 < v.val then some (⟨v.val - 1, by omega⟩, .inl (0, j)) else none
  | .inr (s, dir, j) => some (s.partner v, .inr (s, dir.rev, j))

/-- Direction of an incident bit, in both parts of the layout. -/
def direction : Slot d H w → Fin 2
  | .inl (dir, _) | .inr (_, dir, _) => dir

theorem peer_pair {v u : Fin (2 ^ d)} {p q : Slot d H w} (hp : peer v p = some (u, q)) :
    peer u q = some (v, p) ∧ direction q = (direction p).rev := by
  rcases p with ⟨dir, j⟩ | ⟨s, dir, j⟩
  · by_cases hd : dir = 0
    · subst dir
      by_cases h : v.val + 1 < 2 ^ d
      · simp [peer, h] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨by simp [peer], rfl⟩
      · simp [peer, h] at hp
    · have hdir : dir = 1 := by
        apply Fin.ext
        have := dir.isLt
        have : dir.val ≠ 0 := fun he ↦ hd (Fin.ext he)
        omega
      subst dir
      by_cases h : 0 < v.val
      · simp [peer, h] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have he : v.val - 1 + 1 = v.val := by omega
        exact ⟨by simp [peer, he, v.isLt], rfl⟩
      · simp [peer, h] at hp
  · cases hp
    exact ⟨by simp [peer], rfl⟩

/-- Each actual connection pairs two ports and can be traced from either end. -/
theorem peer_reverse {v u : Fin (2 ^ d)} {p q : Slot d H w} (hp : peer v p = some (u, q)) :
    peer u q = some (v, p) := (peer_pair hp).1

theorem peer_direction {v u : Fin (2 ^ d)} {p q : Slot d H w}
    (hp : peer v p = some (u, q)) : direction q = (direction p).rev := (peer_pair hp).2

theorem rev_eq_zero_iff (i : Fin 2) : i.rev = 0 ↔ i ≠ 0 := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  change 2 - (i.val + 1) = 0 ↔ i.val ≠ 0
  omega

/-- One incident bit position specified by its site and its local communication slot. -/
abbrev Endpoint (d H w : ℕ) := Fin (2 ^ d) × Slot d H w

/-- Shared assignments carry one bit per existing send. There is no independent
assignment to a clamped field or to the receiving copy of a shared bit. -/
def IsSend (x : Endpoint d H w) : Prop :=
  direction x.2 = 0 ∧ (peer x.1 x.2).isSome

instance (x : Endpoint d H w) : Decidable (IsSend x) := by
  unfold IsSend
  infer_instance

/-- A sending endpoint of an existing link, indexing the one Boolean shared with its matching
receiving endpoint. -/
abbrev SharedBit (d H w : ℕ) := {x : Endpoint d H w // IsSend x}

/-- Locate a port's bit in the array of sends. A missing endpoint is zero. -/
def source (x : Endpoint d H w) : Option (Endpoint d H w) :=
  (peer x.1 x.2).map fun y ↦ if direction x.2 = 0 then x else y

theorem source_shared {x s : Endpoint d H w} (hs : source x = some s) : IsSend s := by
  cases h : peer x.1 x.2 with
  | none => simp [source, h] at hs
  | some y =>
    by_cases hx : direction x.2 = 0
    · simp [source, h, hx] at hs
      subst s
      simp [IsSend, hx, h]
    · simp [source, h, hx] at hs
      subst s
      exact ⟨(peer_direction h).trans ((rev_eq_zero_iff _).2 hx), by simp [peer_reverse h]⟩

theorem source_send (s : SharedBit d H w) : source s.val = some s.val := by
  have hh := s.property.2
  cases h : peer s.val.1 s.val.2 with
  | none => simp [h] at hh
  | some y => simp [source, h, s.property.1]

theorem source_peer {x y : Endpoint d H w} (h : peer x.1 x.2 = some y) :
    source x = source y := by
  have hr := peer_reverse h
  have hd := peer_direction h
  by_cases hx : direction x.2 = 0
  · have hy : direction y.2 ≠ 0 := by simpa [hd, rev_eq_zero_iff] using hx
    simp [source, h, hr, hx, hy]
  · have hy : direction y.2 = 0 := hd.trans ((rev_eq_zero_iff _).2 hx)
    simp [source, h, hr, hx, hy]

/-- Clamps and pairwise equality are exactly the constraints on incident bit values. -/
def Compatible (b : Endpoint d H w → Bool) : Prop :=
  (∀ x, peer x.1 x.2 = none → b x = false) ∧
  (∀ x y, peer x.1 x.2 = some y → b x = b y)

def sentValue (b : SharedBit d H w → Bool) (s : Endpoint d H w) : Bool :=
  if h : IsSend s then b ⟨s, h⟩ else false

/-- Shared assignments and compatible incident assignments have equal multiplicities,
including the one-site case where both successor fields are clamped. -/
def assignmentEquiv (d H w : ℕ) :
    (SharedBit d H w → Bool) ≃ {b : Endpoint d H w → Bool // Compatible b} where
  toFun b := ⟨fun x ↦ ((source x).map (sentValue b)).getD false, by
    constructor
    · intro x hx
      simp [source, hx]
    · intro x y hxy
      exact congrArg (fun z ↦ (z.map (sentValue b)).getD false) (source_peer hxy)⟩
  invFun b := fun s ↦ b.val s.val
  left_inv b := funext fun s ↦ by simp [source_send, sentValue, s.property]
  right_inv b := by
    apply Subtype.ext
    funext x
    cases h : peer x.1 x.2 with
    | none => simp [source, h, b.property.1 x h]
    | some y =>
      by_cases hx : direction x.2 = 0
      · have hs : source x = some x := by simp [source, h, hx]
        simp [hs, sentValue, source_shared hs]
      · have hs : source x = some y := by simp [source, h, hx]
        simp [hs, sentValue, source_shared hs, b.property.2 x y h]

end RAMLayout

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSerialization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

variable {w k : ℕ}

theorem WordRecord.record_injective : Function.Injective (WordRecord.record (w := w)) := by
  rintro ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, ⟨_, _⟩⟩ h
  cases h
  rfl

/-- A fixed-length word format with a left inverse. On arbitrary bit strings the
public decoder checks that re-encoding reproduces every bit. -/
structure Format (w k : ℕ) (α : Type*) where
  /-- The fixed array of width-w words that canonically represents a message. -/
  words : α → Fin k → Word w
  /-- Recover a candidate message from a fixed word array, with exact recovery on arrays
  produced by the encoder. -/
  parse : (Fin k → Word w) → α
  parse_words : ∀ a, parse (words a) = a

variable {α : Type*}

/-- Concatenate the message’s word fields in order, with each field written least significant
bit first. -/
def Format.encode (f : Format w k α) (a : α) : Fin (k * w) → Bool := arrayBits k w (f.words a)

/-- Parse the input bits as a word array and accept the resulting message exactly when
re-encoding it reproduces the input. -/
def Format.decode (f : Format w k α) (b : Fin (k * w) → Bool) : Option α :=
  let x := f.parse ((arrayBits k w).symm b)
  if f.encode x = b then some x else none

def kindTag : Kind → Fin 4
  | .init => 1
  | .read => 2
  | .write => 3

def tagWord (hw : 2 ≤ w) (tag : Fin 4) : Word w :=
  ⟨tag.val, tag.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)⟩

/-- `(kind, address, value, start cost, ordinal)`. The all-zero tuple alone
encodes the empty record. The other tags are 1 for init, 2 for read, 3 for write. -/
def recordFormat (hw : 2 ≤ w) : Format w 5 (Option (WordRecord w)) where
  words
    | none => fun _ ↦ 0
    | some r => ![tagWord hw (kindTag r.kind), r.address, r.value, r.startCost, r.ordinal]
  parse a :=
    let mk := fun k ↦ some (WordRecord.mk k (a 1) (a 2) (a 3) (a 4))
    match (a 0).val with
    | 1 => mk .init
    | 2 => mk .read
    | 3 => mk .write
    | _ => none
  parse_words := by
    rintro (_ | ⟨k, a, v, c, j⟩)
    · rfl
    · cases k <;> rfl

/-- Consecutive copies of the same format. Each record occupies its own
complete five-word interval in a sorting block. -/
def Format.replicate (f : Format w k α) (m : ℕ) : Format w (m * k) (Fin m → α) where
  words a i :=
    let p := finProdFinEquiv.symm i
    f.words (a p.1) p.2
  parse a i := f.parse (fun j ↦ a (finProdFinEquiv (i, j)))
  parse_words a := by
    funext i
    simp [f.parse_words]

/-- Format for a sorting block of 4H slots, each occupying five words and holding either a word
record or canonical padding. -/
def blockFormat (H : ℕ) (hw : 2 ≤ w) : Format w (4 * H * 5) (Fin (4 * H) → Option (WordRecord w)) :=
  (recordFormat hw).replicate (4 * H)

/-- The status distinguishes a running state word from an accepted halt.
The actual cumulative cost may equal the global cap. -/
structure Successor (w cap : ℕ) where
  /-- Persistent word passed to a running successor, or the empty option for an accepted halt. -/
  state : Option (Word w)
  /-- Cumulative cost transmitted across the site boundary, bounded inclusively by the global
  cap. -/
  cost : Fin (cap + 1)
  /-- Last padded slot of the sender’s sorted block, transmitted for the predecessor check
  across the site boundary. -/
  lastRecord : Option (WordRecord w)

variable {cap : ℕ}

def controlWords (hw : 2 ≤ w) (hc : cap < 2 ^ w) (s : Successor w cap) : Fin 3 → Word w :=
  ![tagWord hw (if s.state.isSome then 1 else 2),
    ⟨s.cost.val, lt_of_le_of_lt (Nat.le_of_lt_succ s.cost.isLt) hc⟩, s.state.getD 0]

/-- `(status, cost, state)` followed by the last sorted record. Status 1 means
running and 2 means accepted. On a halt the state word is zero. The whole cost,
including a final cost exactly `SH`, fits when `SH < 2^w`. -/
def successorFormat (hw : 2 ≤ w) (hc : cap < 2 ^ w) : Format w 8 (Successor w cap) where
  words s := Fin.append (controlWords hw hc s) ((recordFormat hw).words s.lastRecord)
  parse a :=
    let status := a (Fin.castAdd 5 (0 : Fin 3))
    let cost := a (Fin.castAdd 5 (1 : Fin 3))
    let state := a (Fin.castAdd 5 (2 : Fin 3))
    ⟨if status.val = 1 then some state else none,
      if h : cost.val ≤ cap then ⟨cost.val, Nat.lt_succ_of_le h⟩ else 0,
      (recordFormat hw).parse (fun i ↦ a (Fin.natAdd 3 i))⟩
  parse_words := by
    rintro ⟨state, cost, last⟩
    have h := Nat.le_of_lt_succ cost.isLt
    simp only [Fin.append_left, Fin.append_right, Format.parse_words]
    cases state <;> simp [controlWords, tagWord, h]

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortCompareCost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMMemory RAMSerialization

namespace WordCompare

/-- Word expressions. A conditional selection is evaluated after its three
operands, so the operation count is independent of the input. -/
inductive Expr where
  | field (right : Bool) (index : Fin 5)
  | const (n : Fin 4)
  | eq (a b : Expr)
  | lt (a b : Expr)
  | le (a b : Expr)
  | select (test yes no : Expr)

/-- Two five-word comparison operands indexed by side and by field within each record. -/
abbrev Input := Bool → Fin 5 → ℕ

/-- Evaluate a comparison expression on the two input records, encoding truth by one and
selecting the false arm on a zero test. -/
def Expr.eval (x : Input) : Expr → ℕ
  | .field right index => x right index
  | .const n => n.val
  | .eq a b => if a.eval x = b.eval x then 1 else 0
  | .lt a b => if a.eval x < b.eval x then 1 else 0
  | .le a b => if a.eval x ≤ b.eval x then 1 else 0
  | .select test yes no => if test.eval x = 0 then no.eval x else yes.eval x

/-- Word-operation count for a comparison expression, charging field accesses, constants,
comparisons, and both arms of a select. -/
def Expr.steps : Expr → ℕ
  | .field .. | .const _ => 1
  | .eq a b | .lt a b | .le a b => a.steps + b.steps + 1
  | .select test yes no => test.steps + yes.steps + no.steps + 1

def occupied (right : Bool) : Expr :=
  .select (.lt (.const 3) (.field right 0)) (.const 0) (.lt (.const 0) (.field right 0))

def lexStep (a b tail : Expr) : Expr := .select (.eq a b) tail (.lt a b)

def compareField (i : Fin 5) (tail : Expr) : Expr :=
  lexStep (.field false i) (.field true i) tail

def probeFlag (right : Bool) : Expr := .lt (.const 1) (.field right 0)

/-- The straight-line word comparison for two encoded slots. Tags outside
the occupied range 1--3 compare as empty, as in the parser. -/
def program : Expr :=
  .select (occupied true)
    (.select (occupied false)
      (compareField 1 (lexStep (probeFlag false) (probeFlag true)
        (compareField 3 (compareField 4 (compareField 0 (.le (.field false 2) (.field true 2)))))))
      (.const 0))
    (.const 1)

def tag : Kind → ℕ
  | .init => 1
  | .read => 2
  | .write => 3

/-- Word values of the paper's physical record, viewed as naturals. -/
def slotWords {w : ℕ} (s : OrderedSlot (Word w)) : Fin 5 → ℕ :=
  match s.record with
  | none => fun _ ↦ 0
  | some r => ![tag r.kind, r.address, r.value.val, r.startCost, r.ordinal]

/-- Assemble the comparator input from two five-word arrays, choosing the right array on true
and the left array on false. -/
def inputs (l r : Fin 5 → ℕ) : Input := fun side ↦ if side then r else l

def kindIndex : Kind → ℕ
  | .init => 0
  | .read => 1
  | .write => 2

abbrev Code (V : Type*) :=
  WithTop (Lex (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))) × Lex (ℕ × V)))

def key {V : Type*} (s : OrderedSlot V) : Code V :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.timestamp), toLex (kindIndex r.kind, r.value)))

end WordCompare

/-- Result and elementary word count of the fixed comparator. Natural field
values represent one word for every slot supplied by the word-format parser. -/
def compareSlots {w : ℕ} (s t : OrderedSlot (Word w)) : Bool × ℕ :=
  (decide (WordCompare.program.eval (WordCompare.inputs (WordCompare.slotWords s)
    (WordCompare.slotWords t)) ≠ 0), WordCompare.program.steps)

@[simp] theorem compareSlots_steps {w : ℕ} (s t : OrderedSlot (Word w)) :
    (compareSlots s t).2 = 66 := rfl

/-- The word-level representation supplied by the five-word parser, including
its convention for unknown tags and noncanonical padding. Canonicality is
checked separately by `Format.decode`. -/
def parsedSlot {w : ℕ} (hw : 2 ≤ w) (x : Fin 5 → Word w) : OrderedSlot (Word w) :=
  ⟨((recordFormat hw).parse x).map WordRecord.record⟩

namespace WordCompare

def Occupied (x : Fin 5 → ℕ) : Prop := 0 < x 0 ∧ x 0 ≤ 3

instance (x : Fin 5 → ℕ) : Decidable (Occupied x) :=
  inferInstanceAs (Decidable (0 < x 0 ∧ x 0 ≤ 3))

def normalize (x : Fin 5 → ℕ) : Fin 5 → ℕ := if Occupied x then x else fun _ ↦ 0

end WordCompare

namespace WordCompare

def flag {w : ℕ} (hw : 2 ≤ w) (p : Prop) [Decidable p] : Word w :=
  if p then ⟨1, by have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; omega⟩ else 0

/-- Execute the syntax using genuine `w`-bit words. Each operand is evaluated
before its instruction, including all three inputs of conditional selection. -/
def Expr.runWord {w : ℕ} (hw : 2 ≤ w) (x : Bool → Fin 5 → Word w) : Expr → Word w × ℕ
  | .field b i => (x b i, 1)
  | .const n => (⟨n.val, n.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)⟩, 1)
  | .eq a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 = r.1), l.2 + r.2 + 1)
  | .lt a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 < r.1), l.2 + r.2 + 1)
  | .le a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 ≤ r.1), l.2 + r.2 + 1)
  | .select t a b =>
    let test := t.runWord hw x
    let l := a.runWord hw x
    let r := b.runWord hw x
    (if test.1.val = 0 then r.1 else l.1, test.2 + l.2 + r.2 + 1)

end WordCompare

/-- Evaluation directly on the two received five-word tuples. -/
def compareWords {w : ℕ} (hw : 2 ≤ w) (l r : Fin 5 → Word w) : Bool × ℕ :=
  let output := WordCompare.program.runWord hw (fun side ↦ if side then r else l)
  (decide (output.1.val ≠ 0), output.2)

namespace WordCompare

/-- Lexicographic step on ordinary unsigned word values. -/
def lexBit (a b : ℕ) (tail : Bool) : Bool := if a = b then tail else decide (a < b)

end WordCompare
end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

theorem value_ofFn (w : ℕ) (d : Fin w → Bool) :
    value (List.ofFn d) = ∑ i, (d i).toNat * 2 ^ i.val := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    rw [List.ofFn_succ, value, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← Nat.mul_assoc,
      ← Finset.sum_mul]
    rw [Nat.mul_comm]

theorem value_wordBits {w : ℕ} (a : BurstRAM.Word w) : value (BurstRAM.wordBits a) = a.val := by
  let d := RAMSerialization.wordBits w a
  have he : ((RAMSerialization.wordBits w).symm d).val =
      ∑ i, (finTwoEquiv.symm (d i)).val * 2 ^ i.val := finFunctionFinEquiv_apply _
  have hd (i : Fin w) : (finTwoEquiv.symm (d i)).val = (d i).toNat := by cases d i <;> rfl
  rw [show (RAMSerialization.wordBits w).symm d = a from Equiv.symm_apply_apply _ _] at he
  simpa only [BurstRAM.wordBits, value_ofFn, hd] using he.symm

theorem eq_of_length_value {xs ys : List Bool} (hlen : xs.length = ys.length)
    (hval : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons b xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons d ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases b <;> cases d <;> simp only [value, Bool.toNat_true, Bool.toNat_false] at hval <;>
        first | exact congrArg (_ :: ·) (ih hlen (by omega)) | omega

/-- A synchronous transducer. When the inputs are equally long it reads one
bit from each stack per emitted bit and leaves its final control state. -/
def scan (step : Bool → Bool → Bool → Bool × Bool) : Bool → List Bool → List Bool → List Bool × Bool
  | c, b :: bs, d :: ds =>
    let (out, next) := step c b d
    let (rest, final) := scan step next bs ds
    (out :: rest, final)
  | c, _, _ => ([], c)

theorem length_scan (step : Bool → Bool → Bool → Bool × Bool) (c : Bool) (x y : List Bool)
    (hlen : x.length = y.length) : (scan step c x y).1.length = x.length := by
  induction x generalizing c y with
  | nil => rfl
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds => simp [scan, ih _ _ (Nat.succ.inj hlen)]

/-- Compute the sum bit and outgoing carry for two operand bits and an incoming carry. -/
def addBit (c b d : Bool) : Bool × Bool :=
  ((b ^^ d) ^^ c, (b && d) || (c && (b ^^ d)))

/-- Compute the difference bit and outgoing borrow for two operand bits and an incoming borrow. -/
def subBit (c b d : Bool) : Bool × Bool :=
  ((b ^^ d) ^^ c, (!b && d) || (c && !(b ^^ d)))

/-- Scan paired little-endian bits with a carry and return the sum bits and final carry when
either input ends. -/
abbrev addScan := scan addBit
/-- Scan paired little-endian bits with a borrow and return the difference bits and final
borrow when either input ends. -/
abbrev subScan := scan subBit

theorem length_addScan {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (addScan c x y).1.length = x.length := length_scan _ _ _ _ hlen

theorem length_subScan {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (subScan c x y).1.length = x.length := length_scan _ _ _ _ hlen

theorem addScan_spec {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    value (addScan c x y).1 + 2 ^ x.length * (addScan c x y).2.toNat =
      value x + value y + c.toNat := by
  induction x generalizing c y with
  | nil => cases y <;> simp_all [addScan, scan, value]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have h := ih (c := (addBit c b d).2) (Nat.succ.inj hlen)
      have hlow : (addBit c b d).1.toNat + 2 * (addBit c b d).2.toNat =
          b.toNat + d.toNat + c.toNat := by cases c <;> cases b <;> cases d <;> decide
      simp only [addScan] at h
      simp only [addScan, scan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
      omega

theorem subScan_spec {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    value (subScan c x y).1 + value y + c.toNat =
      value x + 2 ^ x.length * (subScan c x y).2.toNat := by
  induction x generalizing c y with
  | nil => cases y <;> simp_all [subScan, scan, value]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have h := ih (c := (subBit c b d).2) (Nat.succ.inj hlen)
      have hlow : (subBit c b d).1.toNat + d.toNat + c.toNat =
          b.toNat + 2 * (subBit c b d).2.toNat := by cases c <;> cases b <;> cases d <;> decide
      simp only [subScan] at h
      simp only [subScan, scan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
      omega

/-- Parallel Boolean operations use the same scan with a single dummy state. -/
abbrev logicScan (op : Bool → Bool → Bool) := scan (fun _ b d => (op b d, false)) false

theorem logicScan_spec {op : Bool → Bool → Bool} (hzero : op false false = false)
    {x y : List Bool} (hlen : x.length = y.length) :
    value (logicScan op x y).1 = Nat.bitwise op (value x) (value y) := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [value, logicScan, scan]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have hbit (e : Bool) (n : ℕ) : Nat.bit e n = e.toNat + 2 * n := by
        cases e <;> simp [Nat.bit, Nat.add_comm]
      simp only [logicScan, scan, value]
      rw [← hbit b, ← hbit d, Nat.bitwise_bit hzero, hbit, ← ih (Nat.succ.inj hlen)]

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortBlockSlices
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

/-- The physical interval occupied by the five words of the `i`th record. -/
def recordSlice (H w : ℕ) (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H))
    (j : Fin (5 * w)) : Bool :=
  bits ⟨i.val * 5 * w + j.val, by
    calc
      i.val * 5 * w + j.val < (i.val + 1) * (5 * w) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        exact Nat.add_lt_add_left j.isLt _
      _ ≤ (4 * H) * (5 * w) := Nat.mul_le_mul_right _ i.isLt
      _ = RAMLayout.blockBits H w := (Nat.mul_assoc ..).symm⟩

end RAMSerialization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordSlice
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

theorem value_append (xs ys : List Bool) :
    value (xs ++ ys) = value xs + 2 ^ xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    simp only [List.cons_append, value, List.length_cons, pow_succ, ih]
    ring

@[simp] theorem value_zeros (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n <;> simp [List.replicate_succ, value, *]

theorem value_take_mod (xs : List Bool) (n : ℕ) :
    value (xs.take n) = value xs % (2 ^ n) := by
  by_cases hn : n ≤ xs.length
  · have hlen : (xs.take n).length = n := by simp [List.length_take, hn]
    rw [← List.take_append_drop n xs, value_append, List.take_left' hlen, hlen,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simpa [hlen] using value_lt (xs.take n))]
  · have htake : xs.take n = xs := List.take_of_length_le (by omega)
    rw [htake, Nat.mod_eq_of_lt ((value_lt xs).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem value_take_of_lt {xs : List Bool} {n : ℕ} (h : value xs < 2 ^ n) :
    value (xs.take n) = value xs := by rw [value_take_mod, Nat.mod_eq_of_lt h]

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordDivision
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Return the quotient bit and new remainder. The high zero on the divisor
allows the left-shifted candidate to use its carry bit. -/
def divideStep (d : List Bool) (b : Bool) (r : List Bool) : Bool × List Bool :=
  let candidate := b :: r
  let trial := subScan false candidate (d ++ [false])
  if trial.2 then (false, candidate.take d.length) else (true, trial.1.take d.length)

theorem divideStep_spec {d r : List Bool} (b : Bool)
    (hlen : r.length = d.length) (hr : value r < value d) :
    let t := divideStep d b r
    t.2.length = d.length ∧ value t.2 < value d ∧
      value d * t.1.toNat + value t.2 = b.toNat + 2 * value r := by
  let x := b :: r
  let y := d ++ [false]
  let trial := subScan false x y
  have hxy : x.length = y.length := by simp [x, y, hlen]
  have ht : trial.1.length = d.length + 1 := by simpa [trial, x, hlen] using length_subScan hxy
  have he := subScan_spec (c := false) hxy
  change value trial.1 + value y + false.toNat = value x + 2 ^ x.length * trial.2.toNat at he
  have hy : value y = value d := by simp [y, value_append, value]
  have hx : value x = b.toNat + 2 * value r := rfl
  have hbl : b.toNat ≤ 1 := by cases b <;> decide
  have htrial := value_lt trial.1
  have hd := value_lt d
  rw [ht] at htrial
  rw [hy, show x.length = d.length + 1 by simp [x, hlen]] at he
  dsimp only
  cases hb : trial.2 with
  | false =>
    simp only [hb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at he
    have hv : value trial.1 < value d := by omega
    have hout : divideStep d b r = (true, trial.1.take d.length) := by
      unfold divideStep
      change (if trial.2 then _ else _ : Bool × List Bool) = _
      simp [hb]; rfl
    rw [hout]
    rw [value_take_of_lt (hv.trans hd)]
    exact ⟨by simp [ht], hv, by simp only [Bool.toNat_true, Nat.mul_one]; omega⟩
  | true =>
    simp only [hb, Bool.toNat_false, Nat.add_zero, Bool.toNat_true, Nat.mul_one] at he
    have hv : value x < value d := by omega
    have hout : divideStep d b r = (false, x.take d.length) := by
      unfold divideStep
      change (if trial.2 then _ else _ : Bool × List Bool) = _
      simp [hb]; rfl
    rw [hout]
    have hlen' : d.length ≤ x.length := by simp [x, hlen]
    rw [value_take_of_lt (hv.trans hd)]
    exact ⟨by simp [hlen'], hv, by simp [hx]⟩

/-- The recursive result on the tail is the result on the already consumed
higher-order prefix. Quotient bits are consed in little-endian order. -/
def dividePass (d : List Bool) : List Bool → List Bool × List Bool
  | [] => ([], List.replicate d.length false)
  | b :: xs =>
    let old := dividePass d xs
    let next := divideStep d b old.2
    (next.1 :: old.1, next.2)

theorem dividePass_spec (d xs : List Bool) (hd : 0 < value d) :
    let t := dividePass d xs
    t.1.length = xs.length ∧ t.2.length = d.length ∧ value t.2 < value d ∧
      value d * value t.1 + value t.2 = value xs := by
  induction xs with
  | nil => simp [dividePass, value, hd]
  | cons b xs ih =>
    obtain ⟨hq, hr, hlt, he⟩ := ih
    obtain ⟨hlen, hlt', hstep⟩ := divideStep_spec b hr hlt
    simp only [dividePass, List.length_cons, hq, hlen, hlt', value, true_and, Nat.mul_add]
    rw [← he]
    simp only [Nat.mul_add, Nat.mul_left_comm (value d) 2]
    omega

theorem anyBit_iff (xs : List Bool) : xs.any id = true ↔ 0 < value xs := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih => cases b <;> simp [value, ih]

/-- Both outputs have the width of the input words. For division by zero the
quotient is all zeros and the remainder is the original dividend. -/
def divideWords (x d : List Bool) : List Bool × List Bool :=
  if d.any id then dividePass d x else (List.replicate x.length false, x)

theorem divideWords_spec (x d : List Bool) (hlen : x.length = d.length) :
    let t := divideWords x d
    t.1.length = x.length ∧ t.2.length = x.length ∧
      value t.1 = value x / value d ∧ value t.2 = value x % value d := by
  unfold divideWords
  split
  · rename_i h
    have hd := (anyBit_iff d).mp h
    obtain ⟨hq, hr, hlt, he⟩ := dividePass_spec d x hd
    refine ⟨hq, hr.trans hlen.symm, ?_, ?_⟩
    · rw [← he, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero]
    · rw [← he, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · rename_i h
    have hd : value d = 0 := by have := (anyBit_iff d).not.mp h; omega
    simp [hd]

open BurstRAM PrivateRAM in
/-- The output bit stacks are the words returned by the RAM's division and
remainder opcodes, including at zero width. -/
theorem divideWords_wordBits {w : ℕ} (x d : Word w) :
    divideWords (wordBits x) (wordBits d) =
      (wordBits (BinaryOp.div.eval x d), wordBits (BinaryOp.mod.eval x d)) := by
  obtain ⟨hq, hr, hdiv, hmod⟩ := divideWords_spec (wordBits x) (wordBits d) (by simp)
  simp only [value_wordBits] at hdiv hmod
  have hd : x.val / d.val < 2 ^ w := (Nat.div_le_self ..).trans_lt x.isLt
  have hm : x.val % d.val < 2 ^ w := (Nat.mod_le ..).trans_lt x.isLt
  apply Prod.ext
  · apply eq_of_length_value (by simpa using hq)
    simpa [value_wordBits, BinaryOp.eval, Fin.ofNat, Nat.mod_eq_of_lt hd] using hdiv
  · apply eq_of_length_value (by simpa using hr)
    simpa [value_wordBits, BinaryOp.eval, Fin.ofNat, Nat.mod_eq_of_lt hm] using hmod

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSharedFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

instance (d : ℕ) : Fintype (Layer d) :=
  Fintype.ofEquiv (Fin (layerCount d)) (layerEquiv d).symm

instance (d H w : ℕ) : DecidableEq (SharedBit d H w) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

/-- Index of one transmitted bit, either on an internal successor wire or in a specified site’s
outgoing block for a sorting layer. -/
abbrev SendIndex (d H w : ℕ) :=
  (Fin (2 ^ d - 1) × Fin (8 * w)) ⊕ (Layer d × (Fin (2 ^ d) × Fin (blockBits H w)))

variable {d H w : ℕ}

/-- The physical source endpoint of each indexed send. -/
def sendBit : SendIndex d H w → SharedBit d H w
  | .inl (u, j) =>
    let v : Fin (2 ^ d) := ⟨u.val, by have := u.isLt; omega⟩
    ⟨(v, .inl (0, j)), rfl, by
      have hv : v.val + 1 < 2 ^ d := by have := u.isLt; dsimp [v]; omega
      simp [peer, hv]⟩
  | .inr (s, v, j) => ⟨(v, .inr (s, 0, j)), rfl, by simp [peer]⟩

theorem existing_successor {v : Fin (2 ^ d)} {j : Fin (8 * w)}
    (h : (peer (H := H) v (.inl (0, j))).isSome) : v.val < 2 ^ d - 1 := by
  by_contra hn
  have hh : ¬ v.val + 1 < 2 ^ d := by omega
  simp [peer, hh] at h

/-- Recover the array indices of an actual sender from its endpoint. -/
def indexOfSend (x : SharedBit d H w) : SendIndex d H w :=
  match h : x.val.2 with
  | .inl (dir, j) =>
    .inl (⟨x.val.1.val, existing_successor (H := H) (j := j) (by
      have hd := x.property.1
      have hp := x.property.2
      rw [h] at hd hp
      change dir = 0 at hd
      simpa [hd] using hp)⟩, j)
  | .inr (s, _, j) => .inr (s, x.val.1, j)

/-- Bijection between successor-or-sorting array indices and their physical shared sender
endpoints. -/
def sendIndexEquiv (d H w : ℕ) : SendIndex d H w ≃ SharedBit d H w where
  toFun := sendBit
  invFun := indexOfSend
  left_inv i := by
    rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨⟨v, ⟨dir, j⟩ | ⟨s, dir, j⟩⟩, hd, _⟩ <;>
      change dir = 0 at hd <;> subst dir <;> rfl

/-- One successor vector for each internal boundary and one block vector for
each sorting exchange. Each array entry is the vector sent by the named site. -/
abbrev SendArrays (d H w : ℕ) :=
  (Fin (2 ^ d - 1) → Fin (8 * w) → Bool) ×
    (Layer d → Fin (2 ^ d) → Fin (blockBits H w) → Bool)

/-- Reindex an assignment on shared bits as the array of successor messages and the
layer-by-site array of sorting blocks. -/
def sendArraysEquiv (d H w : ℕ) : (SharedBit d H w → Bool) ≃ SendArrays d H w where
  toFun b := (fun v j ↦ b (sendBit (.inl (v, j))),
    fun s v j ↦ b (sendBit (.inr (s, v, j))))
  invFun a x :=
    match indexOfSend x with
    | .inl (v, j) => a.1 v j
    | .inr (s, v, j) => a.2 s v j
  left_inv b := by
    funext x
    obtain ⟨i, rfl⟩ := (sendIndexEquiv d H w).surjective x
    rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> rfl
  right_inv a := by
    apply Prod.ext
    · funext ⟨v, hv⟩ j
      rfl
    · rfl

/-- Reconstruct compatible incident fields from sender-indexed message arrays. -/
def incidentEquiv (d H w : ℕ) :
    SendArrays d H w ≃ {b : Endpoint d H w → Bool // Compatible b} :=
  (sendArraysEquiv d H w).symm.trans (assignmentEquiv d H w)

/-- Linear local bit address for a site's physical sender arrays. -/
def incidentBits (a : SendArrays d H w) (v : Fin (2 ^ d)) : Fin (width d H w) → Bool :=
  fun i ↦ (incidentEquiv d H w a).val (v, (offset d H w).symm i)

@[simp] theorem incidentBits_offset (a : SendArrays d H w) (v : Fin (2 ^ d)) (p : Slot d H w) :
    incidentBits a v (offset d H w p) = (incidentEquiv d H w a).val (v, p) := by
  simp [incidentBits]

end RAMLayout

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeUnaryWordValue
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.UnaryWord

open BurstRAM TapeWord

/-- Add the incoming carry to a little-endian bit list and retain the overflow bit. -/
def incScan : Bool → List Bool → List Bool × Bool
  | carry, [] => ([], carry)
  | carry, b :: bits =>
    let (rest, final) := incScan (b && carry) bits
    ((b ^^ carry) :: rest, final)

/-- Allocated word width for a program parameter `p` and unary input length `n`. -/
def width (p n : ℕ) : ℕ := (p + 1) * (n + 1)

theorem width_pos (p n : ℕ) : 0 < width p n := Nat.mul_pos (by omega) (by omega)

/-- The encoded length fits even for a zero program parameter. -/
def inputWord (p n : ℕ) : Word (width p n) :=
  ⟨n, by
    have hn : n + 1 ≤ width p n := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.lt_of_succ_le hn).trans (Nat.lt_pow_self (by decide))⟩

@[simp] theorem inputWord_val (p n : ℕ) : (inputWord p n).val = n := rfl

/-- The word one is available for every input, including the empty input. -/
def unitWord (p n : ℕ) : Word (width p n) :=
  ⟨1, lt_of_le_of_lt (width_pos p n) (Nat.lt_pow_self (by decide))⟩

@[simp] theorem unitWord_val (p n : ℕ) : (unitWord p n).val = 1 := rfl

end RAMTape.UnaryWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordMulValue
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Emit the previous multiplicand bit and the current accumulator sum bit.
The finite control retains the shifted-out bit and the adder carry. -/
def mulScan (use : Bool) : Bool → Bool → List Bool → List Bool → List Bool × List Bool
  | carry, prev, b :: xs, d :: ds =>
    let sum := addBit carry (use && b) d
    let out := mulScan use sum.2 b xs ds
    (prev :: out.1, sum.1 :: out.2)
  | _, _, _, _ => ([], [])

/-- Start one shift-and-add scan with zero incoming shift bit and carry. -/
def mulRound (use : Bool) (x acc : List Bool) : List Bool × List Bool :=
  mulScan use false false x acc

/-- Consume the multiplier from low to high, retaining the two output words
between rounds. -/
def mulFold : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | use :: bits, x, acc =>
    let out := mulRound use x acc
    mulFold bits out.1 out.2

theorem length_mulScan (use carry prev : Bool) {x acc : List Bool}
    (hlen : acc.length = x.length) :
    (mulScan use carry prev x acc).1.length = x.length ∧
      (mulScan use carry prev x acc).2.length = x.length := by
  induction x generalizing carry prev acc with
  | nil => cases acc <;> simp [mulScan]
  | cons b xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons d ds =>
      obtain ⟨hx, ha⟩ := ih (addBit carry (use && b) d).2 b (Nat.succ.inj hlen)
      simp [mulScan, hx, ha]

theorem length_mulRound (use : Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    (mulRound use x acc).1.length = x.length ∧ (mulRound use x acc).2.length = x.length :=
  length_mulScan use false false hlen

theorem length_mulFold (bits : List Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    (mulFold bits x acc).length = x.length := by
  induction bits generalizing x acc with
  | nil => exact hlen
  | cons b bits ih =>
    obtain ⟨hx, ha⟩ := length_mulRound b hlen
    exact (ih (ha.trans hx.symm)).trans hx

/-- Each finite scan discards whole multiples of the word modulus. -/
theorem mulScan_overflow (use carry prev : Bool) {x acc : List Bool}
    (hlen : acc.length = x.length) :
    ∃ shiftOverflow addOverflow : ℕ,
      2 * value x + prev.toNat =
        value (mulScan use carry prev x acc).1 + 2 ^ x.length * shiftOverflow ∧
      value acc + use.toNat * value x + carry.toNat =
        value (mulScan use carry prev x acc).2 + 2 ^ x.length * addOverflow := by
  induction x generalizing acc carry prev with
  | nil =>
    cases acc with
    | nil => exact ⟨prev.toNat, carry.toNat, by simp [mulScan, value]⟩
    | cons => simp at hlen
  | cons b xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons d ds =>
      let sum := addBit carry (use && b) d
      obtain ⟨shiftOverflow, addOverflow, hx, ha⟩ := ih sum.2 b (Nat.succ.inj hlen)
      have hbit : d.toNat + use.toNat * b.toNat + carry.toNat =
          sum.1.toNat + 2 * sum.2.toNat := by
        cases use <;> cases b <;> cases d <;> cases carry <;> decide
      refine ⟨shiftOverflow, addOverflow, ?_, ?_⟩
      · change 2 * (b.toNat + 2 * value xs) + prev.toNat =
          prev.toNat + 2 * value (mulScan use sum.2 b xs ds).1 +
            2 ^ (xs.length + 1) * shiftOverflow
        rw [pow_succ, Nat.mul_right_comm _ 2 shiftOverflow]
        omega
      · change (d.toNat + 2 * value ds) + use.toNat * (b.toNat + 2 * value xs) +
          carry.toNat = sum.1.toNat + 2 * value (mulScan use sum.2 b xs ds).2 +
            2 ^ (xs.length + 1) * addOverflow
        rw [pow_succ, Nat.mul_right_comm _ 2 addOverflow, Nat.mul_add,
          ← Nat.mul_assoc use.toNat 2, Nat.mul_right_comm use.toNat 2]
        omega

theorem value_mulRound (use : Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    value (mulRound use x acc).1 = (2 * value x) % 2 ^ x.length ∧
      value (mulRound use x acc).2 = (value acc + use.toNat * value x) % 2 ^ x.length := by
  obtain ⟨sx, sa, hx, ha⟩ := mulScan_overflow use false false hlen
  simp only [Bool.toNat_false, Nat.add_zero] at hx ha
  obtain ⟨hxl, hal⟩ := length_mulRound use hlen
  have bx := value_lt (mulRound use x acc).1
  have ba := value_lt (mulRound use x acc).2
  rw [hxl] at bx
  rw [hal] at ba
  unfold mulRound at bx ba
  rw [hx, ha, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt bx, Nat.mod_eq_of_lt ba]
  exact ⟨rfl, rfl⟩

/-- The full shift-and-add computation, including an arbitrary initial
accumulator, is the low word of the mathematical product plus that accumulator. -/
theorem value_mulFold (bits : List Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    value (mulFold bits x acc) = (value acc + value x * value bits) % 2 ^ x.length := by
  induction bits generalizing x acc with
  | nil =>
    have hb := value_lt acc
    rw [hlen] at hb
    simp [mulFold, value, Nat.mod_eq_of_lt hb]
  | cons b bits ih =>
    obtain ⟨hx, ha⟩ := length_mulRound b hlen
    obtain ⟨hvx, hva⟩ := value_mulRound b hlen
    rw [mulFold, ih (ha.trans hx.symm), hx, hvx, hva, value]
    have h := (Nat.mod_modEq (value acc + b.toNat * value x) (2 ^ x.length)).add
      ((Nat.mod_modEq (2 * value x) (2 ^ x.length)).mul_right (value bits))
    calc
      _ = (value acc + b.toNat * value x + (2 * value x) * value bits) % 2 ^ x.length := h
      _ = _ := by congr 1; ring

theorem value_replicate_false (w : ℕ) : value (List.replicate w false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, value, ih]

/-- Starting with a zero tape produces the canonical bit string of the
word product, including when the word multiplication wraps around. -/
theorem mulFold_wordBits {w : ℕ} (a b : BurstRAM.Word w) :
    mulFold (BurstRAM.wordBits b) (BurstRAM.wordBits a) (List.replicate w false) =
      BurstRAM.wordBits (a * b) := by
  have hlen : (List.replicate w false).length = (BurstRAM.wordBits a).length := by simp
  apply eq_of_length_value
  · simp [length_mulFold _ hlen]
  · rw [value_mulFold _ hlen, value_replicate_false, Nat.zero_add, value_wordBits,
      value_wordBits, value_wordBits, BurstRAM.length_wordBits]
    rfl

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordShiftValue
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open BurstRAM

/-- Drop and fill in the orientation determined by the shift direction. -/
def result (left : Bool) (x : List Bool) (n : ℕ) : List Bool :=
  let z := if left then x.reverse else x
  let y := z.drop n ++ List.replicate (min n z.length) false
  if left then y.reverse else y

@[simp] theorem length_result (left : Bool) (x : List Bool) (n : ℕ) :
    (result left x n).length = x.length := by
  cases left <;> simp [result] <;> omega

theorem value_drop {xs : List Bool} {n : ℕ} (hn : n ≤ xs.length) :
    value (xs.drop n) = value xs / 2 ^ n := by
  have hlen : (xs.take n).length = n := by simp [hn]
  have hlow : value (xs.take n) < 2 ^ n := by simpa only [hlen] using value_lt (xs.take n)
  have h := congrArg value (List.take_append_drop n xs)
  rw [value_append, hlen] at h
  rw [← h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlow, Nat.zero_add]

/-- The bit-string shift computes the RAM shift for every width and amount. -/
theorem result_wordBits {w : ℕ} (left : Bool) (x y : Word w) :
    result left (wordBits x) y.val =
      wordBits ((if left then PrivateRAM.BinaryOp.shiftLeft else .shiftRight).eval x y) := by
  apply eq_of_length_value
  · simp
  rw [value_wordBits]
  by_cases hn : y.val < w
  · have hlen : y.val ≤ (wordBits x).length := by simpa using hn.le
    cases left with
    | false =>
      have hsmall : x.val / 2 ^ y.val < 2 ^ w :=
        (Nat.div_le_self _ _).trans_lt x.isLt
      simp [result, value_append, value_drop hlen, value_wordBits, PrivateRAM.BinaryOp.eval,
        hn, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hsmall]
    | true =>
      have hpow : 2 ^ w = 2 ^ y.val * 2 ^ (w - y.val) := by
        rw [← pow_add, Nat.add_sub_of_le hn.le]
      simp [result, List.drop_reverse, value_append, value_take_mod, value_wordBits, hn.le,
        PrivateRAM.BinaryOp.eval, hn, Nat.shiftLeft_eq, Nat.mul_comm x.val, hpow,
        Nat.mul_mod_mul_left]
  · have hdrop : (wordBits x).length ≤ y.val := by simpa using Nat.le_of_not_gt hn
    have hrev : (wordBits x).reverse.length ≤ y.val := by simpa using hdrop
    cases left <;> simp [result, List.drop_of_length_le hdrop, List.drop_of_length_le hrev,
      PrivateRAM.BinaryOp.eval, hn]

end TapeWord.Shift

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortDecodeCost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization

variable {w : ℕ}

/-- The first component is the decoded value. The second counts word operations. At each
bit charge the loop test, decrement, offset arithmetic, bit load, doubling, addition and
loop branch. Offset arithmetic has two operations, giving eight in total. The final zero
counter test costs one. -/
def scanFrom (b : Fin w → Bool) : (k : ℕ) → k ≤ w → ℕ → ℕ × ℕ
  | 0, _, acc => (acc, 1)
  | k + 1, hk, acc =>
    let bit := b ⟨k, hk⟩
    let r := scanFrom b k (by omega) (acc + acc + bit.toNat)
    (r.1, 8 + r.2)

theorem scanFrom_steps (b : Fin w → Bool) (k : ℕ) (hk : k ≤ w) (acc : ℕ) :
    (scanFrom b k hk acc).2 = 8 * k + 1 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih => simp only [scanFrom, ih]; omega

theorem scanFrom_value (b : Fin w → Bool) (k : ℕ) (hk : k ≤ w) (acc : ℕ) :
    (scanFrom b k hk acc).1 = acc * 2 ^ k + ∑ i : Fin k, (b ⟨i, i.isLt.trans_le hk⟩).toNat * 2 ^ (i : ℕ) := by
  induction k generalizing acc with
  | zero => simp [scanFrom]
  | succ k ih =>
    rw [scanFrom, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc]
    omega

theorem inverse_word_value (b : Fin w → Bool) :
    ((wordBits w).symm b).val = ∑ i, (b i).toNat * 2 ^ (i : ℕ) := by
  change (finFunctionFinEquiv (fun i ↦ finTwoEquiv.symm (b i)) : ℕ) = _
  rw [finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases h : b i <;> rfl

/-- Decode a word once. Charge the initialization of the cursor and accumulator. -/
def scanWord (b : Fin w → Bool) : Word w × ℕ :=
  let result := scanFrom b w le_rfl 0
  (⟨result.1, by
      rw [scanFrom_value, Nat.zero_mul, Nat.zero_add, ← inverse_word_value b]
      exact ((wordBits w).symm b).isLt⟩, result.2 + 2)

@[simp] theorem scanWord_steps (b : Fin w → Bool) : (scanWord b).2 = 8 * w + 3 := by
  simp [scanWord, scanFrom_steps, Nat.add_assoc]

/-- Read the tag register, compare against up to three known tags, and copy four
payload registers into the parsed record. Each failed comparison costs a compare and a
branch. Unknown tags reach the empty-record candidate and are checked below. -/
def parseSaved (a : Fin 5 → Word w) : Option (WordRecord w) × ℕ :=
  let tag := (a 0).val
  let mk := fun k ↦ some (WordRecord.mk k (a 1) (a 2) (a 3) (a 4))
  if tag = 1 then (mk .init, 8)
  else if tag = 2 then (mk .read, 10)
  else if tag = 3 then (mk .write, 12)
  else (none, 8)

/-- Check canonical fields from the highest remaining register downwards. A failed word
comparison exits immediately. Charge the loop test, decrement, two loads, equality and
branch on each iteration, and one test for an empty prefix. -/
def checkPrefix (a b : Fin 5 → Word w) : (k : ℕ) → k ≤ 5 → Bool × ℕ
  | 0, _ => (true, 1)
  | k + 1, hk =>
    if a ⟨k, hk⟩ = b ⟨k, hk⟩ then
      let r := checkPrefix a b k (by omega)
      (r.1, 6 + r.2)
    else (false, 6)

/-- The `5*w` physical bits split into five successive word streams. -/
def readField (b : Fin (5 * w) → Bool) (i : Fin 5) : Word w × ℕ :=
  scanWord (fun j ↦ b (finProdFinEquiv (i, j)))

/-- Scan the five words into registers and run the tag and canonical-field checks.
In addition to their measured costs, charge five register writes, ten operations for
dispatch and writing the five canonical words, and two for the final branch and return.
`some none` is the canonical empty record, and `none` rejects. -/
def decodeSlot (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) : Option (Option (WordRecord w)) × ℕ :=
  let f₀ := readField b 0
  let f₁ := readField b 1
  let f₂ := readField b 2
  let f₃ := readField b 3
  let f₄ := readField b 4
  let a := ![f₀.1, f₁.1, f₂.1, f₃.1, f₄.1]
  let parsed := parseSaved a
  let check := checkPrefix ((recordFormat hw).words parsed.1) a 5 le_rfl
  (if check.1 then some parsed.1 else none,
    f₀.2 + f₁.2 + f₂.2 + f₃.2 + f₄.2 + 5 + parsed.2 + 10 + check.2 + 2)

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PrimedInputRAMLayout
section

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open RAMLayout RAMSerialization

/-- Lengths of the pair's supplied header arrays. -/
structure Lengths where
  /-- Number of bits in the index of each of the two consecutive groups. -/
  index : ℕ
  /-- Number of advice bits supplied in the pair's common header. -/
  advice : ℕ
  /-- Number of supplied cut bits on the incoming side of the first group. -/
  leftCut : ℕ
  /-- Number of shared cut bits chosen between the first and second groups. -/
  middleCut : ℕ
  /-- Number of supplied cut bits on the outgoing side of the second group. -/
  rightCut : ℕ
  /-- Number of header words reserved for each of the left and right cut arrays. -/
  cutCapacity : ℕ
  leftFit : leftCut ≤ cutCapacity
  rightFit : rightCut ≤ cutCapacity

/-- Public fixed offsets of one-bit-per-word header fields. -/
inductive Header (L : Lengths)
  | group (g : Fin 2) (i : Fin L.index)
  | advice (i : Fin L.advice)
  | leftCut (i : Fin L.leftCut)
  | rightCut (i : Fin L.rightCut)
  deriving DecidableEq

/-- Size of the reserved header in words. Three cut lengths precede two group indices, the
advice and two outer cut arrays. -/
def Header.count (L : Lengths) := 3 + 2*L.index + L.advice + 2*L.cutCapacity

variable {P r H w pad : ℕ} {L : Lengths}

end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortPulse
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

theorem opposite_residues (x : ℕ) {n : ℕ} (hn : 0 < n) :
    (x % (2 * n) = x % n ∧ (x + n) % (2 * n) = x % n + n) ∨
    (x % (2 * n) = x % n + n ∧ (x + n) % (2 * n) = x % n) := by
  let r := x % (2 * n)
  have hr : r < 2 * n := Nat.mod_lt _ (by omega)
  have hsmall : r % n = x % n := Nat.mod_mod_of_dvd _ ⟨2, Nat.mul_comm ..⟩
  have hopp : (r + n) % (2 * n) = (x + n) % (2 * n) := Nat.mod_add_mod ..
  change (r = _ ∧ _) ∨ (r = _ ∧ _)
  rw [← hsmall, ← hopp]
  by_cases h : r < n
  · left
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show r + n < 2 * n by omega)]
    exact ⟨rfl, rfl⟩
  · right
    have h₁ : r % n = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h₂ : (r + n) % (2 * n) = r - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h₁, h₂]
    omega

/-- The smaller Boolean output at each opposite pair is a pulse with the
excess over half the original width. -/
theorem pulse_and {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i && pulse (2 * n) shift ones (i + n)) =
      pulse n shift (ones - n) i := by
  simp only [pulse, ← Bool.decide_and, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- The larger Boolean output at each opposite pair is a pulse capped at
half the original width. -/
theorem pulse_or {n : ℕ} (hn : 0 < n) (shift ones i : ℕ) :
    (pulse (2 * n) shift ones i || pulse (2 * n) shift ones (i + n)) =
      pulse n shift (min ones n) i := by
  simp only [pulse, ← Bool.decide_or, decide_eq_decide]
  rw [show i + n + shift = i + shift + n by omega]
  have hlt := Nat.mod_lt (i + shift) hn
  rcases opposite_residues (i + shift) hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂] <;> omega

/-- A rising segment at cut `a` followed by a falling segment at cut `b`
forms one cyclic pulse of length `n - a + b`. -/
theorem pulse_of_segments {n a b i : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hi : i < 2 * n) :
    pulse (2 * n) (2 * n - a) (n - a + b) i =
      if i < n then decide (a ≤ i) else decide (i - n < b) := by
  unfold pulse
  by_cases h : i < a
  · rw [ite_eq_left (show i < n by omega), Nat.mod_eq_of_lt (by omega), decide_eq_decide]
    omega
  · have hm : (i + (2 * n - a)) % (2 * n) = i - a := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm]
    split <;> rw [decide_eq_decide] <;> omega

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortLayers
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

variable [LinearOrder α]

theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [ite_eq_left (by have := Nat.two_pow_pos k; omega)]

theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    ite_eq_right (by omega)]

/-- A phase of addressed layers acts on every aligned block exactly as
`merge`, when that block has the indicated common direction. -/
theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega

/-- Every phase produces a recursively sorted block, ascending for even
block numbers and descending for odd ones. -/
theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMValidatorBoundaryWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open BurstRAM RAMMemory RAMSort RAMSort.WordCompare RAMSerialization

/-- A transcript slot after decoding, either empty or holding a word-valued RAM record. -/
abbrev Slot (w : ℕ) := Option (Record (Word w))
/-- Five machine words making up a physical slot before occupancy and record fields are
decoded. -/
abbrev RawSlot (w : ℕ) := Fin 5 → Word w

abbrev Fields := Fin 5 → ℕ

def occupied (side : Bool) : Expr :=
  .select (.eq (.field side 0) (.const 0)) (.const 0) (.le (.field side 0) (.const 3))

def sameField (i : Fin 5) : Expr := .eq (.field false i) (.field true i)

def readProgram : Expr :=
  .select (.eq (.field true 0) (.const 2))
    (.eq (.field true 2) (.select (occupied false)
      (.select (sameField 1) (.field false 2) (.const 0)) (.const 0)))
    (.const 1)

def requireSame (i : Fin 5) (rest : Expr) : Expr :=
  .select (sameField i) rest (.const 0)

def equalProgram : Expr :=
  .select (occupied false)
    (requireSame 0 (requireSame 1 (requireSame 2 (requireSame 3 (sameField 4)))))
    (.select (occupied true) (.const 0) (.const 1))

variable {w : ℕ}

def typedRun (e : Expr) (a b : Slot w) : Bool × ℕ :=
  (decide (e.eval (inputs (slotWords ⟨a⟩) (slotWords ⟨b⟩)) ≠ 0), e.steps)

/-- Check the value of an occupied read against the preceding physical slot. -/
def readOK (prev curr : Slot w) : Bool × ℕ := typedRun readProgram prev curr

/-- Compare two physical slots, including the timestamp and ordinal of a probe. -/
def equalSlot (a b : Slot w) : Bool × ℕ := typedRun equalProgram a b

def Used (x : Fields) := 0 < x 0 ∧ x 0 ≤ 3

instance (x : Fields) : Decidable (Used x) :=
  inferInstanceAs (Decidable (0 < x 0 ∧ x 0 ≤ 3))

end RAMBoundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMValidatorBoundary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open RAMMemory BurstRAM

variable {B S w : ℕ} {α β V : Type*}

def finish (equal : α → α → Bool × ℕ) (expected : Option α) (previous : α)
    (ok : Bool) (work : ℕ) : Bool × ℕ :=
  match expected with
  | none => (ok, work + 3)
  | some sent =>
    let checked := equal sent previous
    (ok && checked.1, work + checked.2 + 4)

/-- The address argument counts the slots *after* the next slot, decreasing
from `B - 1` to zero. The physical offset is its reversal in `Fin B`. This
passes a constant-size index into a fixed buffer on each iteration. -/
def loop (read equal : α → α → Bool × ℕ) (expected : Option α) (get : Fin B → α) :
    (k : ℕ) → k ≤ B → α → Bool → ℕ → Bool × ℕ
  | 0, _, previous, ok, work => finish equal expected previous ok work
  | k + 1, hk, previous, ok, work =>
    let current := get ⟨k, hk⟩
    let checked := read previous current
    -- Offset subtraction, record loads and register copies, status and loop control.
    loop read equal expected get k (by omega) current (ok && checked.1) (work + checked.2 + 16)

def remaining (get : Fin B → α) (k : ℕ) (hk : k ≤ B) : List α :=
  List.ofFn fun i : Fin k ↦ get (i.rev.castLE hk)

/-- Scan the site's sorted slots in increasing order. The second argument is
absent at the final site. A present field can itself contain padding. -/
def scan (previous : Slot w) (expected : Option (Slot w)) (block : Fin B → Slot w) : Bool × ℕ :=
  loop readOK equalSlot expected (fun i ↦ block i.rev) B le_rfl previous true 0

end RAMBoundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortReplay
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- One comparator layer in an array with `2^b` positions. -/
@[ext] structure Stage (b : ℕ) where
  /-- Bitonic merge phase exponent, whose bit in the global wire index selects the comparison
  direction. -/
  phase : ℕ
  /-- Bit position toggled in the wire index to find its comparator partner in this layer. -/
  stride : ℕ
  stride_lt : stride < phase
  phase_le : phase ≤ b
  deriving DecidableEq

/-- The last `k` layers of phase `a`, in the order of execution. -/
def strides (b a : ℕ) (ha : a ≤ b) : (k : ℕ) → k ≤ a → List (Stage b)
  | 0, _ => []
  | k + 1, hk => ⟨a, k, hk, ha⟩ :: strides b a ha k (Nat.le_of_succ_le hk)

/-- All layers in phases one through `a` of a fixed-width array. -/
def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Stage b)
  | 0, _ => []
  | a + 1, ha => phases b a (Nat.le_of_succ_le ha) ++ strides b (a+1) ha (a+1) le_rfl

variable {α : Type*}

def evaluate [LinearOrder α] {b : ℕ} (layers : List (Stage b)) (x : ℕ → α) : ℕ → α :=
  layers.foldl (fun state s ↦ comparatorLayer s.stride (phaseDirection s.phase) state) x

theorem evaluate_strides [LinearOrder α] (b a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    (x : ℕ → α) :
    evaluate (strides b a ha k hk) x = runStrides k (phaseDirection a) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change evaluate (strides b a ha k _) (comparatorLayer k (phaseDirection a) x) = _
    rw [ih, runStrides]

theorem evaluate_phases [LinearOrder α] (b a : ℕ) (ha : a ≤ b) (x : ℕ → α) :
    evaluate (phases b a ha) x = runPhases a x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [phases, evaluate, List.foldl_append]
    change evaluate (strides b (a+1) ha _ _) (evaluate (phases b a _) x) = _
    rw [ih, evaluate_strides, runPhases]

variable {h d : ℕ}

/-- Exactly one block is sent by each site on a cross-site layer. A local
layer has a unique empty field since its domain `h ≤ s.stride` is empty. -/
abbrev Sends (h d : ℕ) (s : Stage (h+d)) (α : Type*) :=
  h ≤ s.stride → Fin (2 ^ d) → Wires h α

/-- Chronologically arranged outgoing fields. Each receive is addressed to
the corresponding field of its partner site. -/
def Fields (h d : ℕ) (α : Type*) : List (Stage (h+d)) → Type _
  | [] => PUnit
  | s :: ss => Sends h d s α × Fields h d α ss

/-- Arithmetic address of the unique sender supplying this entire block. -/
def sourceSite (s : Stage (h+d)) (hc : h ≤ s.stride) (v : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨partner (s.stride - h) v, partner_lt v.isLt (by have := s.stride_lt; have := s.phase_le; omega)⟩

variable [LinearOrder α]

/-- Update one site's block. Internal strides read both records locally.
Cross-site strides read the partner's outgoing block at the same offset. -/
def localLayer (s : Stage (h+d)) (send : Sends h d s α) (v : Fin (2 ^ d))
    (current : Wires h α) (i : Fin (2 ^ h)) : α :=
  let g := v.val * 2 ^ h + i.val
  let other := if hc : h ≤ s.stride then send hc (sourceSite s hc v) i
    else current ⟨partner s.stride i, partner_lt i.isLt (Nat.lt_of_not_ge hc)⟩
  if g < partner s.stride g then lower (phaseDirection s.phase g) (current i) other
  else upper (phaseDirection s.phase g) other (current i)

/-- Sending the actual pre-comparison records produces the same local block
as the XOR comparator layer. -/
theorem localLayer_block (s : Stage (h+d)) (x : ℕ → α) (v : Fin (2 ^ d)) :
    localLayer s (fun _ u ↦ block h u.val x) v (block h v.val x) =
      block h v.val (comparatorLayer s.stride (phaseDirection s.phase) x) := by
  funext i
  by_cases hc : h ≤ s.stride
  · simp only [localLayer, hc, dite_true, block, comparatorLayer, sourceSite,
      partner_cross v.val i.isLt hc]
  · simp only [localLayer, hc, dite_false, block, comparatorLayer,
      partner_local v.val i.isLt (Nat.lt_of_not_ge hc)]

/-- All outgoing fields agree with this site's computed records. -/
def checks (v : Fin (2 ^ d)) :
    (ss : List (Stage (h+d))) → Fields h d α ss → Wires h α → Prop
  | [], _, _ => True
  | s :: ss, fields, current =>
    (∀ hc, fields.1 hc v = current) ∧ checks v ss fields.2 (localLayer s fields.1 v current)

/-- The site's final records, computed only from its local input and the
cross-site receive fields. -/
def replay (v : Fin (2 ^ d)) :
    (ss : List (Stage (h+d))) → Fields h d α ss → Wires h α → Wires h α
  | [], _, current => current
  | s :: ss, fields, current => replay v ss fields.2 (localLayer s fields.1 v current)

/-- The actual pre-comparison blocks sent throughout a sequence of layers. -/
def actual : (ss : List (Stage (h+d))) → (ℕ → α) → Fields h d α ss
  | [], _ => PUnit.unit
  | s :: ss, x => (fun _ v ↦ block h v.val x,
      actual ss (comparatorLayer s.stride (phaseDirection s.phase) x))

theorem checks_actual (ss : List (Stage (h+d))) (x : ℕ → α) (v : Fin (2 ^ d)) :
    checks v ss (actual ss x) (block h v.val x) := by
  induction ss generalizing x with
  | nil => trivial
  | cons s ss ih =>
    simp only [checks, actual, localLayer_block]
    exact ⟨fun _ ↦ trivial, ih _⟩

/-- The local send checks determine the entire exchange transcript uniquely. -/
theorem fields_eq_actual (ss : List (Stage (h+d))) (fields : Fields h d α ss) (x : ℕ → α)
    (hc : ∀ v, checks v ss fields (block h v.val x)) : fields = actual ss x := by
  induction ss generalizing x with
  | nil => cases fields; rfl
  | cons s ss ih =>
    rcases fields with ⟨f, fs⟩
    have hhead : f = fun _ v ↦ block h v.val x := funext fun h ↦ funext fun v ↦ (hc v).1 h
    subst f
    simp only [checks, localLayer_block] at hc
    exact Prod.ext rfl (ih fs _ (fun v ↦ (hc v).2))

theorem replay_actual (ss : List (Stage (h+d))) (x : ℕ → α) (v : Fin (2 ^ d)) :
    replay v ss (actual ss x) (block h v.val x) = block h v.val (evaluate ss x) := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    simp only [replay, actual, localLayer_block]
    exact ih _

/-- A locally accepted exchange reconstructs the correct globally sorted
records at every site. -/
theorem replay_phases (fields : Fields h d α (phases (h+d) (h+d) le_rfl)) (x : ℕ → α)
    (hc : ∀ v, checks v _ fields (block h v.val x)) (v : Fin (2 ^ d)) :
    replay v _ fields (block h v.val x) = block h v.val (runPhases (h+d) x) := by
  rw [fields_eq_actual _ _ x hc, replay_actual, evaluate_phases]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortFieldIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- The physical fields index exactly the stages with stride at least the
site block width. Physical steps increase as the stride decreases. -/
def crossStageEquiv (h d : ℕ) : RAMLayout.Layer d ≃ {s : Stage (h + d) // h ≤ s.stride} where
  toFun s :=
    ⟨⟨h + s.phase + 1, h + s.siteBit, by
        unfold RAMLayout.Layer.siteBit
        omega, by have := s.phase_lt; omega⟩, Nat.le_add_right ..⟩
  invFun s :=
    ⟨s.val.phase - h - 1, s.val.phase - s.val.stride - 1,
      by have := s.val.phase_le; have := s.val.stride_lt; have := s.property; omega,
      by have := s.val.stride_lt; have := s.property; omega⟩
  left_inv s := by
    apply RAMLayout.Layer.ext
    · dsimp
      omega
    · dsimp [RAMLayout.Layer.siteBit]
      have := s.step_le
      omega
  right_inv s := by
    rcases s with ⟨⟨a, j, hja, hab⟩, hj⟩
    change h ≤ j at hj
    apply Subtype.ext
    apply Stage.ext <;> dsimp [RAMLayout.Layer.siteBit] <;> omega

@[simp] theorem mem_strides {b a k : ℕ} (ha : a ≤ b) (hk : k ≤ a) (s : Stage b) :
    s ∈ strides b a ha k hk ↔ s.phase = a ∧ s.stride < k := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hphase, hstride⟩)
      · exact ⟨rfl, Nat.lt_succ_self k⟩
      · exact ⟨hphase, Nat.lt_succ_of_lt hstride⟩
    · rintro ⟨hphase, hstride⟩
      by_cases h : s.stride = k
      · exact Or.inl (Stage.ext hphase h)
      · exact Or.inr ⟨hphase, by omega⟩

@[simp] theorem mem_phases {b a : ℕ} (ha : a ≤ b) (s : Stage b) :
    s ∈ phases b a ha ↔ s.phase ≤ a := by
  induction a with
  | zero => simp [phases]; have := s.stride_lt; omega
  | succ a ih =>
    rw [phases, List.mem_append, ih, mem_strides]
    have := s.stride_lt
    omega

theorem strides_nodup {b a k : ℕ} (ha : a ≤ b) (hk : k ≤ a) :
    (strides b a ha k hk).Nodup := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.nodup_cons]
    exact ⟨by simp, ih _⟩

/-- Phases one through `a` visit each of their stages exactly once. -/
theorem phases_nodup {b a : ℕ} (ha : a ≤ b) : (phases b a ha).Nodup := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases, List.nodup_append]
    refine ⟨ih _, strides_nodup _ _, ?_⟩
    intro s hs t ht he
    subst t
    have hprev := (mem_phases _ s).mp hs
    have hnext := ((mem_strides _ _ s).mp ht).1
    omega

/-- The full physical schedule includes every allowed `(phase, stride)`. -/
theorem mem_fullPhases {b : ℕ} (s : Stage b) : s ∈ phases b b le_rfl :=
  (mem_phases _ _).mpr s.phase_le

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortFieldEquiv
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {h d : ℕ} {α : Type*}

def bundle : (ss : List (Stage (h+d))) →
    (∀ s ∈ ss, Sends h d s α) → Fields h d α ss
  | [], _ => PUnit.unit
  | s :: ss, f => (f s (List.mem_cons_self ..),
      bundle ss (fun t ht ↦ f t (List.mem_cons_of_mem _ ht)))

def lookup : (ss : List (Stage (h+d))) → Fields h d α ss →
    (∀ s ∈ ss, Sends h d s α)
  | [], _, _, hmem => False.elim (List.not_mem_nil hmem)
  | s :: ss, fields, t, ht =>
    if he : s = t then he ▸ fields.1
    else lookup ss fields.2 t ((List.mem_cons.mp ht).resolve_left (Ne.symm he))

theorem lookup_bundle (ss : List (Stage (h+d)))
    (f : ∀ s ∈ ss, Sends h d s α) : lookup ss (bundle ss f) = f := by
  induction ss with
  | nil => funext s hs; exact False.elim (List.not_mem_nil hs)
  | cons s ss ih =>
    funext t ht
    by_cases he : s = t
    · subst t; simp [lookup, bundle]
    · simp only [lookup, bundle, dite_eq_right he]
      rw [ih]

theorem bundle_lookup (ss : List (Stage (h+d))) (hn : ss.Nodup)
    (fields : Fields h d α ss) : bundle ss (lookup ss fields) = fields := by
  induction ss with
  | nil => cases fields; rfl
  | cons s ss ih =>
    have hs := List.nodup_cons.mp hn
    rcases fields with ⟨f, fs⟩
    apply Prod.ext
    · simp [bundle, lookup]
    · change bundle ss (fun t ht ↦ lookup (s :: ss) (f, fs) t _) = fs
      have he : (fun t ht ↦ lookup (s :: ss) (f, fs) t (List.mem_cons_of_mem s ht)) =
          lookup ss fs := by
        funext t ht
        have hne : s ≠ t := fun e ↦ hs.1 (e ▸ ht)
        simp [lookup, hne]
      rw [he, ih hs.2]

/-- A duplicate-free schedule stores its indexed fields once each. -/
def fieldsOfStages (ss : List (Stage (h+d))) (hn : ss.Nodup) :
    (∀ s ∈ ss, Sends h d s α) ≃ Fields h d α ss where
  toFun := bundle ss
  invFun := lookup ss
  left_inv := lookup_bundle ss
  right_inv := bundle_lookup ss hn

/-- Reindex the sorting fields by their physical layer and source site. -/
def physicalIndex (h d : ℕ) (α : Type*) :
    (RAMLayout.Layer d → Fin (2 ^ d) → Wires h α) ≃ (∀ s : Stage (h+d), Sends h d s α) where
  toFun fields s hc := fields ((crossStageEquiv h d).symm ⟨s, hc⟩)
  invFun fields l := fields ((crossStageEquiv h d) l).val ((crossStageEquiv h d) l).property
  left_inv fields := by funext l; simp
  right_inv fields := by
    funext s hc
    exact congrArg (fun z : {s : Stage (h+d) // h ≤ s.stride} ↦ fields z.val z.property)
      ((crossStageEquiv h d).apply_symm_apply ⟨s, hc⟩)

def restrictIndex (ss : List (Stage (h+d))) (hall : ∀ s, s ∈ ss) :
    (∀ s : Stage (h+d), Sends h d s α) ≃ (∀ s ∈ ss, Sends h d s α) where
  toFun f s _ := f s
  invFun f s := f s (hall s)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijection with the send blocks allocated in the paper's equation (10.1). -/
def physicalFieldsEquiv (h d : ℕ) (α : Type*) :
    (RAMLayout.Layer d → Fin (2 ^ d) → Wires h α) ≃
      Fields h d α (phases (h+d) (h+d) le_rfl) :=
  (physicalIndex h d α).trans ((restrictIndex _ mem_fullPhases).trans
    (fieldsOfStages _ (phases_nodup le_rfl)))

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortCostLayout
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

@[simp] theorem length_strides {b a : ℕ} (ha : a ≤ b) (k : ℕ) (hk : k ≤ a) :
    (strides b a ha k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [strides, ih]

/-- Exactly this many comparator layers are visited, regardless of the data. -/
@[simp] theorem length_phases {b : ℕ} (a : ℕ) (ha : a ≤ b) :
    (phases b a ha).length = (a + 1).choose 2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [phases, List.length_append, ih, length_strides,
      Nat.choose_succ_succ (a + 1) 1, Nat.choose_one_right, Nat.add_comm]

/-- A straight-line calculation of addresses and routing flags. Input
registers and public constants are available before this calculation. -/
inductive IndexExpr
  | arg (x : ℕ)
  | add (a b : IndexExpr)
  | sub (a b : IndexExpr)
  | mul (a b : IndexExpr)
  | div (a b : IndexExpr)
  | mod (a b : IndexExpr)
  | xor (a b : IndexExpr)
  | shl (a b : IndexExpr)
  | shr (a b : IndexExpr)

/-- Evaluate a sorting address or routing expression using natural-number arithmetic, shifts,
and exclusive-or. -/
def IndexExpr.eval : IndexExpr → ℕ
  | .arg x => x
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .div a b => a.eval / b.eval
  | .mod a b => a.eval % b.eval
  | .xor a b => a.eval ^^^ b.eval
  | .shl a b => a.eval <<< b.eval
  | .shr a b => a.eval >>> b.eval

/-- Count one operation for every binary node of the routing expression, treating its given
arguments as available registers. -/
def IndexExpr.work : IndexExpr → ℕ
  | .arg _ => 0
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .xor a b | .shl a b | .shr a b =>
      a.work + b.work + 1

/-- Arithmetic expressions for the current index, its comparator partner,
and the direction bit of the phase. -/
def wireIndex (h site off : ℕ) : IndexExpr := .add (.shl (.arg site) (.arg h)) (.arg off)
/-- Comparator partner index obtained by toggling bit j of the global wire index formed from
the site and offset. -/
def wirePartner (h site off j : ℕ) : IndexExpr := .xor (wireIndex h site off) (.shl (.arg 1) (.arg j))
/-- Extract bit a of the global wire index to determine ascending or descending order in phase
a. -/
def directionBit (h site off a : ℕ) : IndexExpr :=
  .mod (.shr (wireIndex h site off) (.arg a)) (.arg 2)

@[simp] theorem wireIndex_eval (h site off : ℕ) :
    (wireIndex h site off).eval = site * 2 ^ h + off := by
  simp [wireIndex, IndexExpr.eval, Nat.shiftLeft_eq]

@[simp] theorem wirePartner_eval (h site off j : ℕ) :
    (wirePartner h site off j).eval = partner j (site * 2 ^ h + off) := by
  simp [wirePartner, IndexExpr.eval, Nat.shiftLeft_eq, partner]

@[simp] theorem directionBit_eval (h site off a : ℕ) :
    decide ((directionBit h site off a).eval = 0) = phaseDirection a (site * 2 ^ h + off) := by
  simp [directionBit, IndexExpr.eval, Nat.shiftRight_eq_div_pow, phaseDirection]

/-- Linear bit address of the first bit of a single five-word record. The
two direction fields at each cross layer immediately follow the two
eight-word successor fields. -/
def fieldStart (h w a j dir off : ℕ) : IndexExpr :=
  let p := IndexExpr.sub (.sub (.arg a) (.arg h)) (.arg 1)
  let step := IndexExpr.sub (.sub (.arg a) (.arg j)) (.arg 1)
  let ord := IndexExpr.add (.div (.mul p (.add p (.arg 1))) (.arg 2)) step
  let width := IndexExpr.mul (.mul (.shl (.arg 1) (.arg h)) (.arg 5)) (.arg w)
  .add (.add (.mul (.arg 16) (.arg w)) (.mul (.add (.mul ord (.arg 2)) (.arg dir)) width))
    (.mul (.mul (.arg off) (.arg 5)) (.arg w))

@[simp] theorem fieldStart_work (h w a j dir off : ℕ) :
    (fieldStart h w a j dir off).work = 21 := rfl

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortCost
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization RAMMemory

variable {h d w : ℕ}

abbrev Slot (w : ℕ) := OrderedSlot (Word w)

def orderedRecord (r : Option (WordRecord w)) : Slot w := ⟨r.map WordRecord.record⟩

/-- Parse one record at its exact linear address in the incident bit array.
In addition to the word scan, each of its `5*w` reads adds the record's base
to the within-record bit index. -/
def readSlot (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2 ^ h)) : Option (OrderedSlot (Word w)) × ℕ :=
  let start := fieldStart h w s.phase s.stride dir.val i.val
  let decoded := decodeSlot hw (fun bit ↦ incident (start.eval + bit.val))
  (decoded.1.map orderedRecord, start.work + 5*w + decoded.2)

def emptySlot : Slot w := ⟨none⟩

def exchange (keepMin : Bool) (x y : Slot w) : Slot w × ℕ :=
  let cmp := compareSlots x y
  -- One Boolean equality, a branch and five word copies.
  (if cmp.1 == keepMin then x else y, cmp.2 + 7)

/-- Result of processing one wire offset in a local sorting layer, with its selected record,
validation flag, and work charge. -/
structure SiteRow (w : ℕ) where
  /-- Padded record selected by the comparator for this wire in the next layer. -/
  slot : OrderedSlot (Word w)
  /-- Per-offset validation flag. At a cross-site layer it checks both encodings and agreement
  of the outgoing record with the current wire. -/
  ok : Bool
  /-- Word operations charged to addressing, reading, checking, and comparing the records at
  this offset. -/
  steps : ℕ

/-- One bounded per-offset operation. Local strides have no incident fields.
The additional constant steps cover tag-presence checks, Boolean operations,
five output writes and offset-loop control. -/
def scanRow (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
    (current : Wires h (Slot w)) (i : Fin (2^h)) : SiteRow w :=
  let g := wireIndex h v.val i.val
  let p := wirePartner h v.val i.val s.stride
  let dir := directionBit h v.val i.val s.phase
  let keepMin := decide (g.eval < p.eval) == decide (dir.eval = 0)
  let addressWork := g.work + p.work + dir.work + 2
  if hc : h ≤ s.stride then
    let out := readSlot hw incident s 0 i
    let inc := readSlot hw incident s 1 i
    let sent := out.1.getD emptySlot
    let ab := compareSlots sent (current i)
    let ba := compareSlots (current i) sent
    let next := exchange keepMin (current i) (inc.1.getD emptySlot)
    ⟨next.1, out.1.isSome && inc.1.isSome && ab.1 && ba.1,
      addressWork + out.2 + inc.2 + ab.2 + ba.2 + next.2 + 20⟩
  else
    let other := current ⟨partner s.stride i, partner_lt i.isLt (Nat.lt_of_not_ge hc)⟩
    let next := exchange keepMin (current i) other
    -- Shift/xor for the local partner, plus writes and loop control.
    ⟨next.1, true, addressWork + next.2 + 12⟩

/-- What the local send and receive field parsers return for this layer.
The receive field comes from the unique designated partner. -/
def Loads (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (send : Sends h d s (Slot w))
    (v : Fin (2^d)) : Prop :=
  ∀ hc : h ≤ s.stride, ∀ i,
    (readSlot hw incident s 0 i).1 = some (send hc v i) ∧
    (readSlot hw incident s 1 i).1 = some (send hc (sourceSite s hc v) i)

/-- Output array, status flag and work accumulated during a materialized
scan of one site block or of several consecutive layers. -/
structure Scan (h w : ℕ) where
  /-- The site’s array of padded records after the scanned sorting layers. -/
  block : Wires h (Slot w)
  /-- Conjunction of the per-offset validation flags over the layers processed by the scan. -/
  ok : Bool
  /-- Accumulated word work of the site’s scan, including the row charges and public loop
  overhead. -/
  steps : ℕ

/-- Tabulate all offsets into the next buffer, retaining the conjunction of
their flags. Each row is computed once. The two buffers can swap roles. -/
def scanLayer (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (v : Fin (2^d)) (current : Wires h (Slot w)) : Scan h w :=
  let rows := Vector.ofFn (scanRow hw incident s v current)
  ⟨fun i ↦ rows[i.val].slot, (List.ofFn (fun i : Fin (2^h) ↦ rows[i.val].ok)).all id,
    (∑ i : Fin (2^h), rows[i.val].steps) + 4⟩

/-- Public phase and stride loops. Rejection is latched, so the upper bound
also covers arbitrary messages after the first failing check. -/
def scanStages (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d)) :
    List (Stage (h+d)) → Wires h (Slot w) → Scan h w
  | [], current => ⟨current, true, 1⟩
  | s :: ss, current =>
    let step := scanLayer hw incident s v current
    let rest := scanStages hw incident v ss step.block
    ⟨rest.block, step.ok && rest.ok, step.steps + rest.steps + 5⟩

/-- Successful raw parsing of all chronological send/receive fields into
the corresponding records of a replay assignment. -/
def LoadsStages (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d)) :
    (ss : List (Stage (h+d))) → Fields h d (Slot w) ss → Prop
  | [], _ => True
  | s :: ss, fields => Loads hw incident s fields.1 v ∧ LoadsStages hw incident v ss fields.2

/-- Emit the `k` stride entries of a phase directly onto a supplied suffix.
Each iteration tests and decrements the counter, writes the two stage words,
and links the new entry. -/
def emitStrides (b a : ℕ) (ha : a ≤ b) :
    (k : ℕ) → k ≤ a → List (Stage b) → List (Stage b) × ℕ
  | 0, _, tail => (tail, 1)
  | k+1, hk, tail =>
    let rest := emitStrides b a ha k (Nat.le_of_succ_le hk) tail
    (⟨a,k,hk,ha⟩ :: rest.1, rest.2 + 5)

theorem emitStrides_spec (b a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    (tail : List (Stage b)) :
    emitStrides b a ha k hk tail = (strides b a ha k hk ++ tail, 1 + 5*k) := by
  induction k with
  | zero => simp [emitStrides, strides]
  | succ k ih => simp [emitStrides, strides, ih, Nat.mul_add, Nat.add_assoc]

/-- Generate the public chronological layer schedule in a single pass,
using a suffix accumulator. The construction copies each stage only once. -/
def emitPhases (b : ℕ) : (a : ℕ) → a ≤ b → List (Stage b) → List (Stage b) × ℕ
  | 0, _, tail => (tail, 1)
  | a+1, ha, tail =>
    let suffix := emitStrides b (a+1) ha (a+1) le_rfl tail
    let result := emitPhases b a (Nat.le_of_succ_le ha) suffix.1
    (result.1, suffix.2 + result.2 + 4)

/-- Exact word charge for emitting the public phase and stride schedule. -/
theorem emitPhases_spec (b a : ℕ) (ha : a ≤ b) (tail : List (Stage b)) :
    emitPhases b a ha tail = (phases b a ha ++ tail, 1 + 5*a + 5*(a+1).choose 2) := by
  induction a generalizing tail with
  | zero => simp [emitPhases, phases]
  | succ a ih =>
    simp only [emitPhases, emitStrides_spec, ih, phases, List.append_assoc,
      Nat.choose_succ_succ (a+1) 1, Nat.choose_one_right, Nat.reduceSucc, Prod.mk.injEq, true_and]
    omega

/-- Complete costed sorting subroutine, including the linear-time generation
of all comparator layers. -/
def scanSort (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) : Scan h w :=
  if h+d = 0 then ⟨current, true, 1⟩
  else
    let stages := emitPhases (h+d) (h+d) le_rfl []
    let run := scanStages hw incident v stages.1 current
    ⟨run.block, run.ok, stages.2 + run.steps + 1⟩

@[simp] theorem scanSort_block (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).block =
      (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).block := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    rfl
  · simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]

@[simp] theorem scanSort_ok (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).ok =
      (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).ok := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    rfl
  · simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMRecordIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Reading consecutive aligned blocks enumerates exactly the entries of the large block. -/
theorem flatten_ofFn_blocks (h d : ℕ) (x : ℕ → α) :
    (List.ofFn fun v : Fin (2 ^ d) ↦ List.ofFn (block h v.val x)).flatten =
      List.ofFn (block (h + d) 0 x) := by
  have hs : 2 ^ (h + d) = 2 ^ d * 2 ^ h := by rw [Nat.add_comm, Nat.pow_add]
  rw [List.ofFn_congr hs, List.ofFn_mul]
  simp only [block, Nat.zero_mul, Nat.zero_add]
  rfl

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortCorrect
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl

theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl

theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl

theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, ite_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, ite_true, decide_eq_decide]
        omega

theorem bits_join_pulse (b k t : ℕ) (hk : k ≤ 2 ^ b) (ht : t ≤ 2 ^ b) :
    join (orderedBits b true k) (orderedBits b false t) =
      pulseBlock (b+1) (2 * 2 ^ b - (2 ^ b - k)) (k + t) := by
  funext i
  have hi := i.isLt
  have hw := width_succ b
  have hseg := pulse_of_segments (n := 2 ^ b) (a := 2 ^ b - k) (b := t)
    (Nat.sub_le ..) ht (i := i.val) (by omega)
  have hc : 2 ^ b - (2 ^ b - k) = k := by omega
  rw [hc] at hseg
  simp only [pulseBlock, hw, hseg, join, orderedBits, ite_true, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- The network sorts every Boolean block into a single run of zeros and a
single run of ones in the requested order. -/
theorem sort_bits (b : ℕ) (up : Bool) (x : Wires b Bool) :
    ∃ k ≤ 2 ^ b, sort b up x = orderedBits b up k := by
  induction b generalizing up with
  | zero =>
    refine ⟨if x 0 then 1 else 0, ?_, ?_⟩
    · split <;> decide
    · funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi]
      cases h : x 0 <;> cases up <;> simp [sort, orderedBits, h]
  | succ b ih =>
    obtain ⟨k, hk, h₀⟩ := ih true (lo x)
    obtain ⟨t, ht, h₁⟩ := ih false (hi x)
    have hkt : k + t ≤ 2 ^ (b + 1) := by have := width_succ b; omega
    refine ⟨k + t, hkt, ?_⟩
    rw [sort, h₀, h₁, bits_join_pulse b k t hk ht, merge_pulse _ _ _ _ hkt]

theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)

/-- Batcher's ascending network sorts the entire block. -/
theorem sort_monotone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Monotone (sort b true x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b true x i ≤ a)
  have hmap := sort_map cut (cut_mono _) b true x
  obtain ⟨k, _, hbits⟩ := sort_bits b true (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hj.mpr (hi.trans (Nat.add_le_add_right hij k))

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortPerm
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- In wire order, joining two contiguous blocks concatenates their record lists. -/
theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]

theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]

variable [LinearOrder α]

/-- A single parallel comparison layer preserves all input records. -/
theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega

/-- A merge phase preserves the multiset of records of the input block. -/
theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))

/-- The full network preserves every record and its multiplicity. -/
theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMMemoryMessages
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

/-- Blocks of ordered record slots sent by each site at each cross-site sorting layer. -/
abbrev SortSends (h d w : ℕ) :=
  RAMLayout.Layer d → Fin (2 ^ d) → Wires h (OrderedSlot (Word w))

/-- All outgoing sorting blocks and the last sorted records passed along successor links for
the memory check. -/
@[ext] structure MemoryMessages (h d w : ℕ) where
  /-- Claimed outgoing record block for every site at every cross-site sorting layer. -/
  sortSends : SortSends h d w
  /-- Claimed last record sent to each succeeding site for checking the boundary of its sorted
  block. -/
  lastRecords : RAMBoundary.Sends (2 ^ d) (Word w)

variable {h d w : ℕ}

abbrev schedule (h d : ℕ) := phases (h + d) (h + d) le_rfl

/-- The final local block is computed from the local records and the incident
sort sends, with the receive for each cross-layer taken from its XOR partner. -/
def outputAt (m : MemoryMessages h d w) (v : Fin (2^d)) (input : Wires h (OrderedSlot (Word w))) :
    Wires h (Option (Record (Word w))) :=
  fun i => (replay v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ m.sortSends) input i).record

/-- The site passes its sorting-layer message checks and verifies its output reads using the
predecessor record at its block boundary. -/
def MemoryAt (m : MemoryMessages h d w) (v : Fin (2^d)) (input : Wires h (OrderedSlot (Word w))) :
    Prop :=
  checks v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ m.sortSends) input ∧
    RAMBoundary.checkAt (Nat.two_pow_pos h) m.lastRecords v (outputAt m v input)

/-- The site's block after running the full sorting network, with each ordered slot projected
to its optional memory record. -/
def sortedBlock (h d : ℕ) (x : ℕ → OrderedSlot (Word w)) (v : Fin (2^d)) :
    Wires h (Option (Record (Word w))) :=
  fun i => (block h v.val (runPhases (h + d) x) i).record

/-- The genuine sorting messages and predecessor records, computed in their
order of use. -/
def actualMemoryMessages (h d : ℕ) (x : ℕ → OrderedSlot (Word w)) : MemoryMessages h d w where
  sortSends := (physicalFieldsEquiv.{0,0} h d _).symm (actual (schedule h d) x)
  lastRecords := RAMBoundary.actual (Nat.two_pow_pos h) (sortedBlock h d x)

/-- Local checks force both families of messages. The only remaining test is
the immediate-predecessor rule in the sorted array. -/
theorem memoryAt_iff (m : MemoryMessages h d w) (x : ℕ → OrderedSlot (Word w)) :
    (∀ v, MemoryAt m v (block h v.val x)) ↔
      m = actualMemoryMessages h d x ∧
      PaddedCheck none (RAMBoundary.flat (sortedBlock h d x)) := by
  constructor
  · intro hm
    have hc := fun v => (hm v).1
    have hout (v) : outputAt m v (block h v.val x) = sortedBlock h d x v := by
      funext i
      exact congrArg (fun f : Wires h (OrderedSlot (Word w)) => (f i).record)
        (replay_phases _ x hc v)
    have hb := (RAMBoundary.checks_iff (Nat.two_pow_pos h) (sortedBlock h d x) m.lastRecords).mp
      (fun v => by change RAMBoundary.checkAt _ _ _ _; rw [← hout v]; exact (hm v).2)
    refine ⟨MemoryMessages.ext ?_ hb.2, hb.1⟩
    apply (physicalFieldsEquiv.{0,0} h d _).injective
    change _ = (physicalFieldsEquiv.{0,0} h d _) ((physicalFieldsEquiv.{0,0} h d _).symm _)
    rw [Equiv.apply_symm_apply]
    exact fields_eq_actual _ _ x hc
  · rintro ⟨rfl, hb⟩
    let msg := actualMemoryMessages h d x
    have hc (v) : checks v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ msg.sortSends)
        (block h v.val x) := by
      change checks v _ ((physicalFieldsEquiv.{0,0} h d _) ((physicalFieldsEquiv.{0,0} h d _).symm _)) _
      rw [Equiv.apply_symm_apply]
      exact checks_actual ..
    intro v
    refine ⟨hc v, ?_⟩
    have hout : outputAt msg v (block h v.val x) = sortedBlock h d x v := by
      funext i
      exact congrArg (fun f : Wires h (OrderedSlot (Word w)) => (f i).record)
        (replay_phases _ x hc v)
    change RAMBoundary.checkAt _ _ _ (outputAt msg v _)
    rw [hout]
    exact (RAMBoundary.checks_iff _ _ _).mpr ⟨hb, rfl⟩ v

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMMessageBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*} [LinearOrder α] {h d : ℕ} {P : α → Prop}

theorem comparatorLayer_preserves (j : ℕ) (direction : ℕ → Bool)
    {x : ℕ → α} (hx : ∀ i, P (x i)) (i : ℕ) : P (comparatorLayer j direction x i) := by
  simp only [comparatorLayer, lower, upper, min_def, max_def]
  split <;> split <;> split <;> exact hx _

theorem runStrides_preserves (k : ℕ) (direction : ℕ → Bool)
    {x : ℕ → α} (hx : ∀ i, P (x i)) : ∀ i, P (runStrides k direction x i) := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (comparatorLayer_preserves _ _ hx)

theorem runPhases_preserves (a : ℕ) {x : ℕ → α} (hx : ∀ i, P (x i)) :
    ∀ i, P (runPhases a x i) := by
  induction a with
  | zero => exact hx
  | succ a ih => exact runStrides_preserves _ _ ih

theorem actual_stage_preserves (ss : List (Stage (h + d))) (hn : ss.Nodup)
    {x : ℕ → α} (hx : ∀ i, P (x i)) (f : ∀ s ∈ ss, Sends h d s α)
    (hf : fieldsOfStages ss hn f = actual ss x) :
    ∀ s hs hc v i, P (f s hs hc v i) := by
  induction ss generalizing x with
  | nil => intro s hs; exact False.elim (List.not_mem_nil hs)
  | cons s ss ih =>
    have hhead : f s (List.mem_cons_self ..) = fun _ v ↦ block h v.val x :=
      congrArg Prod.fst hf
    let tail := fun (t : Stage (h + d)) (ht : t ∈ ss) ↦ f t (List.mem_cons_of_mem s ht)
    have htail : fieldsOfStages ss (List.nodup_cons.mp hn).2 tail =
        actual ss (comparatorLayer s.stride (phaseDirection s.phase) x) := congrArg Prod.snd hf
    intro t ht hc v i
    rcases List.mem_cons.mp ht with rfl | hm
    · rw [hhead]
      exact hx _
    · exact ih _ (comparatorLayer_preserves _ _ hx) tail htail t hm hc v i

/-- Every physical sort send is a pre-comparison block whose records retain
any pointwise property shared by all input records. -/
theorem actual_sortSends_preserves (h d : ℕ) {x : ℕ → α} (hx : ∀ i, P (x i))
    (l : RAMLayout.Layer d) (v : Fin (2 ^ d)) (i : Fin (2 ^ h)) :
    P ((physicalFieldsEquiv h d α).symm (actual (phases (h+d) (h+d) le_rfl) x) l v i) := by
  let ss := phases (h+d) (h+d) le_rfl
  let sent := (physicalFieldsEquiv h d α).symm (actual ss x)
  let f := fun (s : Stage (h+d)) (_ : s ∈ ss) (hc : h ≤ s.stride) ↦
    sent ((crossStageEquiv h d).symm ⟨s, hc⟩)
  have hf : fieldsOfStages ss (phases_nodup le_rfl) f = actual ss x :=
    (physicalFieldsEquiv h d α).apply_symm_apply _
  let t := crossStageEquiv h d l
  have ht := actual_stage_preserves ss _ hx f hf t.val (mem_fullPhases _) t.property v i
  change P (sent ((crossStageEquiv h d).symm t) v i) at ht
  simpa only [t, Equiv.symm_apply_apply] using ht

end RAMSort

namespace BurstRAM

open RAMMemory RAMSort

variable {w h d e : ℕ}

/-- Every present record in a sorting message or last-record message has address and timestamp
fields representable at the word width. -/
def MemoryMessages.FitsWord (m : MemoryMessages h d w) : Prop :=
  (∀ l v i t, t ∈ (m.sortSends l v i).record → RecordFitsWord t) ∧
    (∀ j t, t ∈ m.lastRecords j → RecordFitsWord t)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSuccessor
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- The status and persistent state form a tagged option. A halted state has
one representation, independently of the last persistent word. -/
@[ext] structure Cut (w : ℕ) where
  /-- Cumulative cost of the computation up to this boundary between site segments. -/
  cost : ℕ
  /-- Persistent state at the cut while the computation is running, or the empty option after
  an accepting halt. -/
  state : Option (Word w)
  deriving DecidableEq

/-- Advance the cut through the given call reports by adding their call-and-probe costs and
taking the resulting persistent state. -/
def Cut.advance (c : Cut w) (xs : List (Report w)) : Cut w :=
  ⟨c.cost + RAMBuckets.cost Report.probes xs, endState c.state xs⟩

@[simp] theorem Cut.advance_nil (c : Cut w) : c.advance [] = c := by
  cases c
  simp [Cut.advance, RAMBuckets.cost, endState]

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTranscript
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

/-- Shared successor cuts and sorting-network messages of one transcript. -/
@[ext] structure Messages (d e w : ℕ) where
  /-- Successor cut at each boundary between consecutive sites. -/
  chain : Fin (2^d - 1) → Cut w
  /-- Shared sorting-network data for verifying memory consistency. -/
  memory : MemoryMessages (2+e) d w

variable {d e w : ℕ} {C : Type*}

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryBits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary TapeWord

/-- Position in the tag scan, distinguishing the low bit, second bit, and remaining high bits. -/
inductive TagPhase where
  | low | second | high
  deriving DecidableEq

instance : Fintype TagPhase :=
  ⟨{.low, .second, .high}, fun p ↦ by cases p <;> simp⟩

/-- Finite summary of the two tags, field comparisons, and zero test accumulated while scanning
adjacent records. -/
structure Flags where
  /-- Position of the next tag bit in the low, second, or high part of the word. -/
  phase : TagPhase
  /-- Running test that the predecessor tag denotes an occupied slot. -/
  prevUsed : Bool
  /-- Running test that the current tag denotes an occupied slot. -/
  currUsed : Bool
  /-- Running test that the current tag denotes a read. -/
  currRead : Bool
  /-- Whether all address-bit pairs compared so far agree. -/
  addressEq : Bool
  /-- Whether all value-bit pairs compared so far agree. -/
  valueEq : Bool
  /-- Whether every current value bit examined so far is zero. -/
  currZero : Bool
  /-- Whether every pair of record bits examined so far agrees. -/
  allEqual : Bool
  deriving DecidableEq

set_option synthInstance.maxSize 4096 in
deriving instance Fintype for Flags

/-- Start at the low tag bit with empty comparisons and zero tests satisfied. -/
def initial : Flags := ⟨.low, false, false, false, true, true, true, true⟩

def payload (j : Fin 5) (s : Flags) (eq zero : Bool) : Flags :=
  {s with addressEq := if j = 1 then s.addressEq && eq else s.addressEq
          valueEq := if j = 2 then s.valueEq && eq else s.valueEq
          currZero := if j = 2 then s.currZero && zero else s.currZero
          allEqual := s.allEqual && eq}

def highTag (s : Flags) (az bz eq : Bool) : Flags :=
  {s with prevUsed := s.prevUsed && az, currUsed := s.currUsed && bz,
          currRead := s.currRead && bz, allEqual := s.allEqual && eq}

/-- One physical bit pair. After the first two tag bits, any set bit makes the
corresponding tag invalid. This requires only three phases for every width. -/
def stepField (j : Fin 5) (s : Flags) (a b : Bool) : Flags :=
  if j = 0 then
    match s.phase with
    | .low => {s with phase := .second, prevUsed := a, currUsed := b, currRead := !b,
                      allEqual := s.allEqual && (a == b)}
    | .second => {s with phase := .high, prevUsed := s.prevUsed || a, currUsed := s.currUsed || b,
                         currRead := s.currRead && b, allEqual := s.allEqual && (a == b)}
    | .high => highTag s (!a) (!b) (a == b)
  else payload j s (a == b) (!b)

/-- Fold a paired-bit update over two words until either stream ends. -/
def foldWord (next : Flags → Bool → Bool → Flags) : Flags → List Bool → List Bool → Flags
  | s, a :: as, b :: bs => foldWord next (next s a b) as bs
  | s, _, _ => s

/-- Compare the bits of a single field using its field-specific flag update. -/
abbrev foldField (j : Fin 5) := foldWord (stepField j)

@[simp] theorem foldField_nil (j : Fin 5) (s : Flags) (ys : List Bool) :
    foldField j s [] ys = s := rfl

/-- Scan the specified field indices in order, passing each comparison’s flags to the next. -/
def foldFields : List (Fin 5) → Flags → (Fin 5 → List Bool) → (Fin 5 → List Bool) → Flags
  | [], s, _, _ => s
  | j :: js, s, a, b => foldFields js (foldField j s (a j) (b j)) a b

variable {w : ℕ}

/-- The five fields of a physical slot, each encoded as a low-bit-first word. -/
def recordWords (a : RawSlot w) : List (List Bool) := List.ofFn fun i ↦ BurstRAM.wordBits (a i)

/-- Compare two complete physical slots from the initial flags in field order. -/
def foldRecord (a b : RawSlot w) : Flags :=
  foldFields (List.finRange 5) initial (fun i ↦ BurstRAM.wordBits (a i)) (fun i ↦ BurstRAM.wordBits (b i))

/-- Accept a read if its value matches an occupied predecessor at the same address, or is zero
when there is no such predecessor. -/
def checked (s : Flags) : Bool :=
  !s.currRead || (if s.prevUsed && s.addressEq then s.valueEq else s.currZero)

/-- For an occupied predecessor require complete record equality. For an unused predecessor
require an unused current slot. -/
def equalChecked (s : Flags) : Bool := if s.prevUsed then s.allEqual else !s.currUsed

def tagSummary (a b : ℕ) (eq : Bool) : Flags :=
  {initial with phase := .high, prevUsed := decide (0 < a ∧ a ≤ 3), currUsed := decide (0 < b ∧ b ≤ 3),
                currRead := decide (b = 2), allEqual := eq}

abbrev Used {w : ℕ} (a : RawSlot w) : Prop := 0 < (a 0).val ∧ (a 0).val ≤ 3

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryDecision
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary RAMMemory RAMSort

variable {w B : ℕ}

/-- Flatten the five word encodings of one physical slot into its bit stream. -/
def recordBytes (x : RawSlot w) : List Bool := (recordWords x).flatten

/-- Concatenate the physical slot encodings in block order. -/
def blockBytes (xs : List (RawSlot w)) : List Bool := xs.flatMap recordBytes

@[simp] theorem length_recordBytes (x : RawSlot w) : (recordBytes x).length = 5 * w := by
  simp [recordBytes, recordWords]
  omega

@[simp] theorem length_blockBytes (xs : List (RawSlot w)) :
    (blockBytes xs).length = xs.length * (5 * w) := by
  simp [blockBytes, List.length_flatMap]

/-- Each visited record replaces the predecessor, even after a failed check. -/
def rows (previous : RawSlot w) (records : List (RawSlot w)) (ok : Bool) : RawSlot w × Bool :=
  match records with
  | [] => (previous, ok)
  | current :: rest => rows current rest (ok && checked (foldRecord previous current))

/-- An interior send is compared with the last physical record. At either
missing edge the transmitted bits must all be zero. -/
def decision (hasPrev hasNext : Bool) (previous sent : RawSlot w)
    (records : List (RawSlot w)) : Bool :=
  let result := rows previous records (hasPrev || (recordBytes previous).all (!·))
  result.2 && if hasNext then equalChecked (foldRecord result.1 sent) else (recordBytes sent).all (!·)

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMBitTranscript
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMLayout RAMSerialization

variable {d e w : ℕ} {C : Type*}

/-- The sorting proof numbers each site block by its logarithmic length. -/
def recordPosition (e : ℕ) : Fin (2 ^ (2 + e)) ≃ Fin (4 * 2 ^ e) :=
  finCongr (by rw [pow_add]; rfl)

/-- Word-bounded messages with exactly the fields present in the bit layout. -/
abbrev PackedMessages (d e w : ℕ) :=
  (Fin (2 ^ d - 1) → Successor w (2 ^ d * 2 ^ e)) ×
    (Layer d → Fin (2 ^ d) → Fin (4 * 2 ^ e) → Option (WordRecord w))

/-- Convert packed successor words and sorting blocks to chain and memory messages, widening
each present record and retaining its position. -/
def unpackMessages (p : PackedMessages d e w) : Messages d e w where
  chain i := ⟨(p.1 i).cost.val, (p.1 i).state⟩
  memory := ⟨fun l v j ↦ ⟨(p.2 l v (recordPosition e j)).map WordRecord.record⟩,
    fun i ↦ (p.1 i).lastRecord.map WordRecord.record⟩

/-- Encode each outgoing message independently. -/
def messageBits (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (p : PackedMessages d e w) :
    SendArrays d (2 ^ e) w :=
  (fun i ↦ (successorFormat hw hc).encode (p.1 i),
    fun l v ↦ (blockFormat (2 ^ e) hw).encode (p.2 l v))

/-- Parsing uses the fixed length of each field. Malformed patterns have a
candidate parse but fail the sender's canonicality check below. -/
def parseMessages (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) (b : SendArrays d (2 ^ e) w) :
    PackedMessages d e w :=
  (fun i ↦ (successorFormat hw hc).parse ((arrayBits 8 w).symm (b.1 i)),
    fun l v ↦ (blockFormat (2 ^ e) hw).parse ((arrayBits _ w).symm (b.2 l v)))

@[simp] theorem parse_messageBits (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w)
    (p : PackedMessages d e w) : parseMessages hw hc (messageBits hw hc p) = p := by
  simp [parseMessages, messageBits, Format.encode, Format.parse_words]

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortIncident
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- Extend the finite local bit array by zero at unused addresses. -/
def readIncident {n : ℕ} (inc : Fin n → Bool) (a : ℕ) : Bool :=
  if h : a < n then inc ⟨a, h⟩ else false

@[simp] theorem readIncident_at {n : ℕ} (inc : Fin n → Bool) (i : Fin n) :
    readIncident inc i.val = inc i := by simp [readIncident, i.isLt]

end RAMSort

namespace BurstRAM

open RAMLayout RAMSort

variable {d e w : ℕ}

/-- Read the bit at a site’s linear incident address from its shared sender arrays, returning
false beyond the incident layout. -/
def sortIncident (b : SendArrays d (2^e) w) (v : Fin (2^d)) (a : ℕ) : Bool :=
  readIncident (fun j ↦ (incidentEquiv d (2^e) w b).val (v, (offset d (2^e) w).symm j)) a

@[simp] theorem sortIncident_offset (b : SendArrays d (2^e) w) (v : Fin (2^d))
    (slot : RAMLayout.Slot d (2^e) w) :
    sortIncident b v (offset d (2^e) w slot).val = (incidentEquiv d (2^e) w b).val (v, slot) := by
  simp [sortIncident]

theorem record_width (e : ℕ) : 2^(2+e) = 4*2^e := by rw [Nat.pow_add]

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMSortScanMessages
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMLayout RAMSerialization RAMMemory RAMSort

variable {d e w : ℕ}

abbrev layers (e d : ℕ) := phases ((2+e)+d) ((2+e)+d) le_rfl

def physicalLayer (s : Stage ((2+e)+d)) (hs : 2+e ≤ s.stride) :=
  (crossStageEquiv (2+e) d).symm ⟨s, hs⟩

/-- Both blocks actually incident at this site in each cross-layer have
canonical record encoding. -/
def SortCanonical (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (b : SendArrays d (2^e) w)
    (v : Fin (2^d)) : Prop :=
  ∀ l, b.2 l v = (messageBits hw hc (parseMessages hw hc b)).2 l v ∧
    b.2 l (l.partner v) = (messageBits hw hc (parseMessages hw hc b)).2 l (l.partner v)

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.RationalBinary
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

/-- Consume a word, emitting its unary length, independently of its bits. -/
def unaryLength (a b : K) : Program K := .loop a (.seq (.drop a) (.push b true))

lemma eval_unaryLength {a b : K} (hab : a≠b) (s : Store K) :
    Eval (unaryLength a b) s
      (update (update s a []) b (List.replicate (s a).length true ++ s b))
      (4*(s a).length+1) := by
  generalize he : s a=w
  induction w generalizing s with
  | nil =>
    have hh : update (update s a []) b (s b)=s := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;> simp_all
    simpa [unaryLength,he,hh] using (Eval.whileNil (p:=Program.seq (.drop a) (.push b true)) he)
  | cons x w ih =>
    let u := update s a w
    let v := update u b (true::s b)
    have e1 : Eval (Program.drop a) s u 1 := by simpa [u,he] using Eval.drop a s
    have e2 : Eval (Program.push b true) u v 1 := by simpa [v,u,Ne.symm hab] using Eval.push b true u
    have e3 := ih v (by simp [v,u,hab])
    have hh := Eval.whileCons (by simp [he]) (Eval.seq e1 e2) e3
    have heq : update (update v a []) b (List.replicate w.length true ++ v b) =
        update (update s a []) b (List.replicate (x::w).length true ++ s b) := by
      funext k; by_cases ha : k=a <;> by_cases hb : k=b <;>
        simp_all [v,u,List.replicate_add,List.append_assoc]
    rw [heq] at hh
    convert hh using 1 <;> simp [unaryLength] ; omega

end RationalHitting.StackLanguage

namespace RationalHitting.RationalCanonical

end RationalHitting.RationalCanonical

namespace RationalHitting
namespace StackLanguage
open Function

end StackLanguage
end RationalHitting

namespace RationalHitting.StackLanguage
open Function

end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.ProcedurePairs
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
variable {K L : Type} [DecidableEq K] [DecidableEq L]

namespace Procedure
variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A → B} {g : A → C}

end Procedure
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function
variable {K : Type} [DecidableEq K]

namespace Procedure
variable {A B : Type}

def reverseWord : Procedure id id (List.reverse : List Bool → List Bool) where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := reverse 0 1
  bound := 2*TimeBound.variable+1
  correct a := ⟨2*a.length+1,by simp,eval_reverse_single (by decide) a⟩
  size a := by simp; omega

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.ProcedureControl
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Procedure
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A → B}

/-- Give a procedure a single external input/output port. The two transfers
are real stack programs; scratch registers remain clean. -/
def toPort (p : Procedure ca cb f) : Procedure ca cb f where
  Registers := p.Registers ⊕ Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := Sum.inr 0
  output := Sum.inr 0
  program := .seq (move (Sum.inr 0) (Sum.inl p.input) (Sum.inr 1))
    (.seq (p.program.rename Sum.inl) (move (Sum.inl p.output) (Sum.inr 0) (Sum.inr 1)))
  bound := 5*p.bound+4*TimeBound.variable+8
  correct a := by
    obtain ⟨t,ht,hp⟩ := p.correct a
    refine ⟨1+(4*(ca a).length+3)+(1+t+(4*(cb (f a)).length+3)),?_,?_⟩
    · have hs := p.size a
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
      omega
    · exact Eval.seq (Eval.move_single (by simp) (by simp) (by simp) _)
        (Eval.seq (hp.rename_single Sum.inl Sum.inl_injective)
          (Eval.move_single (by simp) (by simp) (by simp) _))
  size a := by
    have hs := p.size a
    simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,TimeBound.eval_variable]
    omega

end Procedure

namespace Procedure
variable {A B C K : Type} [Fintype K] [DecidableEq K]
  {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool} {f : A×B → C}

end Procedure
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Procedure
variable {A B K : Type} [Fintype K] [DecidableEq K]
  {ca : A → List Bool} {cb : B → List Bool} {f g : A → B}

def rename (p : Procedure ca cb f) (e : p.Registers → K) (he : Injective e) : Procedure ca cb f where
  Registers := K
  finite := inferInstance
  decEq := inferInstance
  input := e p.input
  output := e p.output
  program := p.program.rename e
  bound := p.bound
  correct a := by
    obtain ⟨t,ht,he'⟩ := p.correct a
    exact ⟨t,ht,he'.rename_single e he⟩
  size := p.size

/-- Deterministic Boolean branching on a serialized pair. Only the selected
finite subprogram runs; the tag is physically consumed. -/
def branch (p : Procedure ca cb f) (q : Procedure ca cb g) :
    Procedure (pairCode boolCode ca) cb (fun a => if a.1 then f a.2 else g a.2) := by
  let R := (p.Registers ⊕ q.Registers) ⊕ Fin 3
  let e₁ : p.toPort.Registers → R := Sum.map Sum.inl Fin.castSucc
  let e₂ : q.toPort.Registers → R := Sum.map Sum.inr Fin.castSucc
  have he₁ : Injective e₁ := Sum.inl_injective.sumMap (Fin.castSucc_injective 2)
  have he₂ : Injective e₂ := Sum.inr_injective.sumMap (Fin.castSucc_injective 2)
  let p' := p.toPort.rename e₁ he₁
  let q' := q.toPort.rename e₂ he₂
  let port : R := Sum.inr 0
  let flag : R := Sum.inr 2
  let tmp : R := Sum.inr 1
  have hfp : flag≠port := by simp [flag,port,R]
  have hft : flag≠tmp := by simp [flag,tmp,R]
  have hpt : port≠tmp := by simp [port,tmp,R]
  have hp : p'.input=port ∧ p'.output=port := ⟨rfl,rfl⟩
  have hq : q'.input=port ∧ q'.output=port := ⟨rfl,rfl⟩
  let P := Program.seq (splitPair flag port tmp)
    (.branch flag .skip (.seq (.drop flag) q'.program) (.seq (.drop flag) p'.program))
  refine {
    Registers := R
    finite := inferInstance
    decEq := inferInstance
    input := port
    output := port
    program := P
    bound := p'.bound+q'.bound+25
    correct := ?_
    size := ?_ }
  · intro a
    have hs := eval_splitPair (a:=flag) (b:=port) (tmp:=tmp) hfp hft hpt
      (boolCode a.1) (ca a.2)
    simp only [boolCode_length] at hs
    have hd : Eval (.drop flag) (both flag port (boolCode a.1) (ca a.2)) (single port (ca a.2)) 1 := by
      have hh := Eval.drop flag (both flag port (boolCode a.1) (ca a.2))
      have hx : update (both flag port (boolCode a.1) (ca a.2)) flag [] = single port (ca a.2) := by
        rw [both_comm hfp]
        simp only [both,update_idem]
        exact update_eq_self_iff.mpr (by simp [hfp])
      rw [both_first hfp] at hh
      change Eval _ _ (update (both flag port (boolCode a.1) (ca a.2)) flag []) 1 at hh
      rw [hx] at hh
      exact hh
    have hlen : (ca a.2).length+1≤(pairCode boolCode ca a).length+1 := by simp
    cases hb : a.1 with
    | false =>
      obtain ⟨t,ht,he⟩ := q'.correct a.2
      rw [hq.1,hq.2] at he
      refine ⟨1+17+(1+(1+1+t)),?_,?_⟩
      · have ht' := ht.trans (q'.bound.monotone hlen)
        simp only [TimeBound.eval_add,TimeBound.eval_numeral]
        omega
      · simp only [Bool.false_eq_true,↓reduceIte]
        exact Eval.seq hs (Eval.branchFalse (ls:=[]) (by simp only [both_first hfp,boolCode,hb]) (Eval.seq hd he))
    | true =>
      obtain ⟨t,ht,he⟩ := p'.correct a.2
      rw [hp.1,hp.2] at he
      refine ⟨1+17+(1+(1+1+t)),?_,?_⟩
      · have ht' := ht.trans (p'.bound.monotone hlen)
        simp only [TimeBound.eval_add,TimeBound.eval_numeral]
        omega
      · simp only [↓reduceIte]
        exact Eval.seq hs (Eval.branchTrue (ls:=[]) (by simp only [both_first hfp,boolCode,hb]) (Eval.seq hd he))
  · intro a
    have hlen : (ca a.2).length+1≤(pairCode boolCode ca a).length+1 := by simp
    have h₁ := (p'.size a.2).trans (p'.bound.monotone hlen)
    have h₂ := (q'.size a.2).trans (q'.bound.monotone hlen)
    simp only [TimeBound.eval_add,TimeBound.eval_numeral]
    split <;> omega

end Procedure
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Procedure
variable {A : Type} {ca : A → List Bool} {f : A → A}

def iterateProgram (p : Procedure ca ca f) : Program (p.Registers ⊕ Unit) :=
  .loop (Sum.inr ()) (.seq (p.program.rename Sum.inl) (.drop (Sum.inr ())))

lemma eval_iterateProgram (p : Procedure ca ca f) (hport : p.output=p.input)
    (n : ℕ) (a : A) (B : ℕ) (hb : ∀ i≤n, (ca (f^[i] a)).length≤B) :
    ∃ t≤n*(p.bound.eval (B+1)+3)+1,
    Eval (iterateProgram p) (both (Sum.inl p.input) (Sum.inr ()) (ca a) (unaryCode n))
      (single (Sum.inl p.input) (ca (f^[n] a))) t := by
  induction n generalizing a with
  | zero =>
    refine ⟨1,by simp,?_⟩
    simpa only [unaryCode_zero,both_nil_right (by simp : (Sum.inl p.input : p.Registers ⊕ Unit)≠Sum.inr ()),iterate_zero,id_eq,iterateProgram] using
      (Eval.whileNil (p:=.seq (p.program.rename Sum.inl) (.drop (Sum.inr ())))
        (show both (Sum.inl p.input) (Sum.inr ()) (ca a) [] (Sum.inr ())=[] by simp))
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := p.correct a
    have hsize := hb 0 (by omega)
    simp only [iterate_zero,id_eq] at hsize
    have hu' := hu.trans (p.bound.monotone (Nat.add_le_add_right hsize 1))
    have hb' : ∀ i≤n, (ca (f^[i] (f a))).length≤B := by
      intro i hi
      simpa only [iterate_succ_apply] using hb (i+1) (by omega)
    obtain ⟨v,hv,hev⟩ := ih (f a) hb'
    rw [hport] at he
    have he' := he.rename_both (Sum.inl : p.Registers → p.Registers ⊕ Unit) Sum.inl_injective
      (Sum.inr ()) (unaryCode (n+1)) (by intro k; simp)
    have hd : Eval (.drop (Sum.inr ()))
        (both (Sum.inl p.input) (Sum.inr ()) (ca (f a)) (unaryCode (n+1)))
        (both (Sum.inl p.input) (Sum.inr ()) (ca (f a)) (unaryCode n)) 1 := by
      simpa only [both,both_second,unaryCode_succ,List.tail_cons,update_self,update_idem] using
        Eval.drop (Sum.inr ()) (both (Sum.inl p.input) (Sum.inr ()) (ca (f a)) (unaryCode (n+1)))
    refine ⟨1+(1+u+1)+v,?_,?_⟩
    · nlinarith only [hu',hv]
    · have hh := Eval.whileCons (by simp :
        both (Sum.inl p.input) (Sum.inr ()) (ca a) (unaryCode (n+1)) (Sum.inr ())≠[])
        (Eval.seq he' hd) hev
      simpa only [iterateProgram,iterate_succ_apply] using hh

/-- Bounded iteration is compiled to a real finite loop. The semantic size
invariant is a proof obligation, not a loop oracle or added main hypothesis. -/
def iterate (p : Procedure ca ca f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (ca (f^[i] a)).length≤Q.eval ((pairCode unaryCode ca (n,a)).length+1)) :
    Procedure (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  let q := p.toPort
  let r : Procedure (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := {
    Registers := (q.Registers ⊕ Unit) ⊕ Unit
    finite := inferInstance
    decEq := inferInstance
    input := Sum.inl (Sum.inl q.input)
    output := Sum.inl (Sum.inl q.input)
    program := .seq (splitPair (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl q.input)) (Sum.inr ()))
      ((iterateProgram q).rename Sum.inl)
    bound := TimeBound.variable*(q.bound.comp (Q+1)+3)+7*TimeBound.variable+Q+12
    correct a := by
      obtain ⟨t,ht,he⟩ := eval_iterateProgram q rfl a.1 a.2
        (Q.eval ((pairCode unaryCode ca a).length+1)) (by simpa only [Prod.mk.eta] using hQ a.1 a.2)
      refine ⟨1+(7*a.1+10)+t,?_,?_⟩
      · have hn : a.1 ≤ (pairCode unaryCode ca a).length+1 := by simp; omega
        have ht' := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
        simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
          TimeBound.eval_variable,TimeBound.eval_comp]
        omega
      · have hs := eval_splitPair (tmp:=Sum.inr ()) (by simp : (Sum.inl (Sum.inr ()) : (q.Registers ⊕ Unit) ⊕ Unit)≠Sum.inl (Sum.inl q.input))
          (by simp) (by simp) (unaryCode a.1) (ca a.2)
        simp only [unaryCode_length] at hs
        rw [both_comm (by simp : (Sum.inl (Sum.inr ()) : (q.Registers ⊕ Unit) ⊕ Unit)≠Sum.inl (Sum.inl q.input))] at hs
        exact Eval.seq hs (by
          simpa only [extend_both Sum.inl Sum.inl_injective,
            extend_single Sum.inl Sum.inl_injective] using
            he.rename (Sum.inl : (q.Registers ⊕ Unit) → (q.Registers ⊕ Unit) ⊕ Unit) Sum.inl_injective (fun _ => []))
    size a := by
      have hs := hQ a.1 a.2 a.1 le_rfl
      simp only [Prod.mk.eta] at hs
      simp only [TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
          TimeBound.eval_variable,TimeBound.eval_comp]
      omega }
  exact r

end Procedure
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.Feasibility
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function
namespace Feasible
variable {A B C D : Type} {ca : A → List Bool} {cb : B → List Bool}
  {cc : C → List Bool} {cd : D → List Bool} {f : A → B} {g : B → C}

theorem id (ca : A → List Bool) : Feasible ca ca _root_.id := ⟨Procedure.identity ca⟩
theorem const (ca : A → List Bool) (cb : B → List Bool) (b : B) :
    Feasible ca cb (fun _ => b) := ⟨Procedure.const ca cb b⟩
theorem comp (hg : Feasible cb cc g) (hf : Feasible ca cb f) : Feasible ca cc (g ∘ f) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨q.comp p⟩
theorem pair {f : A → B} {g : A → C} (hf : Feasible ca cb f) (hg : Feasible ca cc g) :
    Feasible ca (pairCode cb cc) (fun a => (f a,g a)) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.pair q⟩
theorem fst (ca : A → List Bool) (cb : B → List Bool) :
    Feasible (pairCode ca cb) ca Prod.fst := ⟨Procedure.fst ca cb⟩
theorem snd (ca : A → List Bool) (cb : B → List Bool) :
    Feasible (pairCode ca cb) cb Prod.snd := ⟨Procedure.snd ca cb⟩

theorem recode {A' B' : Type} (hf : Feasible ca cb f) (ca' : A' → List Bool)
    (cb' : B' → List Bool) (f' : A' → B') (e : A' → A)
    (hi : ∀ a,ca (e a)=ca' a) (ho : ∀ a,cb (f (e a))=cb' (f' a)) : Feasible ca' cb' f' := by
  obtain ⟨p⟩ := hf; exact ⟨p.recode ca' cb' f' e hi ho⟩
theorem of_eq {g : A → B} (hf : Feasible ca cb f) (h : ∀ a,f a=g a) : Feasible ca cb g := by
  have : f=g := funext h
  simpa only [this] using hf

theorem branch {f g : A → B} (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible (pairCode boolCode ca) cb (fun a => if a.1 then f a.2 else g a.2) := by
  obtain ⟨p⟩ := hf; obtain ⟨q⟩ := hg; exact ⟨p.branch q⟩
theorem cond {c : A → Bool} {f g : A → B} (hc : Feasible ca boolCode c)
    (hf : Feasible ca cb f) (hg : Feasible ca cb g) :
    Feasible ca cb (fun a => if c a then f a else g a) :=
  (hf.branch hg).comp (hc.pair (id ca))

theorem iterate {f : A → A} (hf : Feasible ca ca f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (ca (f^[i] a)).length≤Q.eval ((pairCode unaryCode ca (n,a)).length+1)) :
    Feasible (pairCode unaryCode ca) ca (fun a => f^[a.1] a.2) := by
  obtain ⟨p⟩ := hf; exact ⟨p.iterate Q hQ⟩

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.TimeBound

end RationalHitting.TimeBound

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

end Procedure
namespace Feasible

theorem binaryAdd : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1+a.2) :=
  ⟨Procedure.binaryAdd⟩
theorem binaryMul : Feasible (pairCode Nat.bits Nat.bits) Nat.bits (fun a => a.1*a.2) :=
  ⟨Procedure.binaryMul⟩

end Feasible
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.Tabulation
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

end Feasible

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

export Coding (code)

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]

@[fun_prop] theorem id : Poly (fun a : A => a) := Feasible.id code
@[fun_prop] theorem const (b : B) : Poly (fun _ : A => b) := Feasible.const code code b
@[fun_prop] theorem comp {f : A → B} {g : B → C} (hg : Poly g) (hf : Poly f) :
    Poly (fun a => g (f a)) := Feasible.comp hg hf
@[fun_prop] theorem pair {f : A → B} {g : A → C} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a,g a)) := Feasible.pair hf hg
@[fun_prop] theorem fst : Poly (Prod.fst : A×B → A) := Feasible.fst code code
@[fun_prop] theorem snd : Poly (Prod.snd : A×B → B) := Feasible.snd code code

theorem of_eq {f g : A → B} (hf : Poly f) (h : ∀ a,f a=g a) : Poly g :=
  Feasible.of_eq hf h

@[fun_prop] theorem cond {c : A → Bool} {f g : A → B} (hc : Poly c)
    (hf : Poly f) (hg : Poly g) : Poly (fun a => if c a then f a else g a) :=
  Feasible.cond hc hf hg

@[fun_prop] theorem natAdd : Poly (fun a : ℕ×ℕ => a.1+a.2) := Feasible.binaryAdd
@[fun_prop] theorem natMul : Poly (fun a : ℕ×ℕ => a.1*a.2) := Feasible.binaryMul




end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.TeamRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRecords

open VPVNP

/-- The occupied four-word slot from §7.2. -/
structure Record (Word : Type*) where
  /-- Memory address of the probe. -/
  address : ℕ
  /-- Global tick, zero for initialization. -/
  tick : ℕ
  /-- Guessed previous word. -/
  before : Word
  /-- Word left by the instruction. -/
  after : Word
  deriving DecidableEq

variable {Word : Type*}

/-- Chronological order. Time-zero initialization records are enumerated by address. -/
def Chronological (rs : List (Record Word)) : Prop :=
  rs.Pairwise fun r s => r.tick < s.tick ∨ r.tick = s.tick ∧ r.address < s.address

def previousWord [Zero Word] (p : Option (Record Word)) (a : ℕ) : Word :=
  match p with
  | none => 0
  | some r => if r.address = a then r.after else 0

/-- Test the previous field against the preceding resulting word, or zero at a new address. -/
def NeighborCheck [Zero Word] (prev : Option (Record Word)) : List (Record Word) → Prop
  | [] => True
  | r :: rs => r.before = previousWord prev r.address ∧ NeighborCheck (some r) rs

/-- Chronological execution of the occupied slots from memory `m`. -/
def MemoryCheck (m : ℕ → Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => r.before = m r.address ∧ MemoryCheck (Function.update m r.address r.after) rs

/-- Read half of a physical probe, checking the claimed previous word. -/
def inputRecord (r : Record Word) : RAMMemory.Record Word :=
  ⟨.read, r.address, r.before, r.tick, 2 * r.address⟩

/-- Write half of the same probe. Its ordinal immediately follows the read half. -/
def outputRecord (r : Record Word) : RAMMemory.Record Word :=
  ⟨.write, r.address, r.after, r.tick, 2 * r.address + 1⟩

/-- Two ordinary memory records implementing one four-word before/after probe. -/
def pair (r : Record Word) : List (RAMMemory.Record Word) :=
  [inputRecord r, outputRecord r]

/-- Checking all expanded read/write pairs from a memory is equivalent to checking the probes. -/
theorem memoryCheck_pair (rs : List (Record Word)) (m : ℕ → Word) :
    RAMMemory.ReadsCorrect m (rs.flatMap pair) ↔ MemoryCheck m rs := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    have hread : RAMMemory.afterRecord m (inputRecord r) = m := rfl
    have hwrite : RAMMemory.afterRecord m (outputRecord r) = Function.update m r.address r.after := rfl
    simp only [List.flatMap_cons, pair, List.cons_append, List.nil_append, RAMMemory.ReadsCorrect,
      hread, hwrite, ih, MemoryCheck]
    simp [inputRecord, outputRecord]

/-- Read/write expansion preserves strict chronological ordering, including initializations. -/
theorem pair_chronological {rs : List (Record Word)} (h : Chronological rs) :
    RAMMemory.Chronological (rs.flatMap pair) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨?_, ih ht, ?_⟩
    · simp [pair, inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex]
    · intro a ha b hb
      obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
      have hrs := hr s hs
      simp [pair] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex] <;>
        omega

/-- A fixed path specifies each address and the word to be written, if any. -/
structure Access (Word : Type*) where
  /-- Address read or written. -/
  address : ℕ
  /-- Logical time of this probe. -/
  tick : ℕ
  /-- A present value overwrites the word; an absent value denotes a read. -/
  write : Option Word

/-- Fill a record using a local guess for the previous word. -/
def Access.record (e : Access Word) (v : Word) : Record Word :=
  ⟨e.address, e.tick, v, e.write.getD v⟩

/-- Local instruction checks fix the address, tick and action, leaving the old word to be checked. -/
def Matches (es : List (Access Word)) (rs : List (Record Word)) : Prop :=
  List.Forall₂ (fun (e : Access Word) (r : Record Word) => r = e.record r.before) es rs

/-- The records obtained by executing a fixed path from memory `m`. -/
def transcript (m : ℕ → Word) : List (Access Word) → List (Record Word)
  | [] => []
  | e :: es =>
    let r := e.record (m e.address)
    r :: transcript (Function.update m r.address r.after) es

/-- Every chronological execution supplies all the locally prescribed fields. -/
theorem matches_transcript (m : ℕ → Word) (es : List (Access Word)) :
    Matches es (transcript m es) := by
  induction es generalizing m with
  | nil => exact .nil
  | cons e es ih => exact .cons rfl (ih _)

/-- Given the locally prescribed memory actions, a passing chronological transcript is unique. -/
theorem memoryCheck_iff_transcript {es : List (Access Word)} {rs : List (Record Word)}
    (h : Matches es rs) (m : ℕ → Word) : MemoryCheck m rs ↔ rs = transcript m es := by
  induction h generalizing m with
  | nil => simp [MemoryCheck, transcript]
  | @cons e r es rs he _ ih =>
    change r = e.record r.before at he
    constructor
    · rintro ⟨hbefore, hrest⟩
      have hr : r = e.record (m e.address) := by
        have haddr : r.address = e.address := congrArg Record.address he
        exact he.trans (congrArg e.record (hbefore.trans (congrArg m haddr)))
      rw [transcript, ← hr, ih _ |>.mp hrest]
    · intro eqs
      have hr := (List.cons.inj eqs).1
      refine ⟨?_, (ih _).mpr ?_⟩
      · rw [hr]; rfl
      · simpa only [hr] using (List.cons.inj eqs).2

/-- A padding slot compares above occupied slots, with deterministic payload tie-breaking. -/
structure Slot (Word : Type*) where
  /-- The four-word record, or the unique empty slot. -/
  record : Option (Record Word)

/-- Primary address-time key, then previous and resulting words, with padding last. -/
def Slot.code (s : Slot Word) : WithTop (Lex (Lex (ℕ × ℕ) × Lex (Word × Word))) :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.tick), toLex (r.before, r.after)))

theorem slot_injective : Function.Injective (@Slot.code Word) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases a with
  | none => cases b <;> simp_all [Slot.code]
  | some r =>
    cases b with
    | none => simp [Slot.code] at h
    | some s =>
      cases r; cases s; simp_all [Slot.code]

instance [LinearOrder Word] : LinearOrder (Slot Word) := LinearOrder.lift' Slot.code slot_injective

/-- The valid order of probes in a path. Distinct initialization addresses may share tick zero. -/
def Timed (es : List (Access Word)) : Prop :=
  (es.map fun e => toLex (e.tick, e.address)).Pairwise (· < ·)

/-- The timestamps and addresses on a matching record trace inherit the instruction order. -/
theorem chronological_of_matches {es : List (Access Word)} {rs : List (Record Word)}
    (he : Matches es rs) (ht : Timed es) : Chronological rs := by
  have keys : (rs.map fun r => toLex (r.tick, r.address)) = es.map fun e => toLex (e.tick, e.address) := by
    clear ht
    induction he with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      rw [h]
      rfl
  change (es.map fun e => toLex (e.tick, e.address)).Pairwise (· < ·) at ht
  rw [← keys] at ht
  exact (List.pairwise_map.mp ht).imp fun h => Prod.Lex.toLex_lt_toLex.mp h

/-- Each prescribed input word occupies its own address, with timestamp zero. -/
def initialization (S : ℕ) (header : ℕ → Word) : List (Access Word) :=
  (List.range S).map fun a => ⟨a, 0, some (header a)⟩

/-- Time-zero initialization can precede any correctly ordered trace beginning at tick one. -/
theorem timed_initialization {S : ℕ} {header : ℕ → Word} {es : List (Access Word)}
    (ht : Timed es) (hpos : ∀ e ∈ es, 0 < e.tick) : Timed (initialization S header ++ es) := by
  simp only [Timed, List.map_append, List.pairwise_append, initialization, List.map_map]
  refine ⟨?_, ht, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp fun h => by simpa [Prod.Lex.toLex_lt_toLex] using h
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hpos e he))

/-- Initialization claims zero even on writes and installs precisely the prescribed header.
All subsequent records start from that memory. -/
theorem transcript_initialization [Zero Word] (S : ℕ) (header : ℕ → Word) (es : List (Access Word)) :
    transcript (fun _ => 0) (initialization S header ++ es) =
      (List.range S).map (fun a => ⟨a, 0, 0, header a⟩) ++
        transcript (RAMMemory.initialMemory S header) es := by
  induction S generalizing es with
  | zero =>
    have hm : RAMMemory.initialMemory 0 header = fun _ => 0 := by
      funext a
      simp [RAMMemory.initialMemory]
    simp [initialization, hm]
  | succ S ih =>
    have hinit : initialization (S + 1) header =
        initialization S header ++ [⟨S, 0, some (header S)⟩] := by
      simp [initialization, List.range_succ]
    have hm : Function.update (RAMMemory.initialMemory S header) S (header S) =
        RAMMemory.initialMemory (S + 1) header := by
      funext a
      by_cases ha : a = S
      · subst a; simp [RAMMemory.initialMemory]
      · have hlt : a < S + 1 ↔ a < S := by omega
        simp [Function.update_of_ne ha, RAMMemory.initialMemory, hlt]
    rw [hinit, List.append_assoc, ih, List.range_succ]
    simp [transcript, Access.record, RAMMemory.initialMemory, hm]

/-- A local subroutine reads `q` consecutive words on its first `q` ticks.
The remaining tick of its `q+1` charge emits no memory record. -/
def readBurst (a t : ℕ) : ℕ → List (Access Word)
  | 0 => []
  | q + 1 => ⟨a, t, none⟩ :: readBurst (a + 1) (t + 1) q

/-- Consecutive subroutine reads preserve memory, including the words visible to following
instructions. The returned record at offset `i` contains exactly the word at `a+i`. -/
theorem transcript_readBurst (m : ℕ → Word) (a t q : ℕ) (es : List (Access Word)) :
    transcript m (readBurst a t q ++ es) =
      (List.ofFn fun i : Fin q => ⟨a + i.val, t + i.val, m (a + i.val), m (a + i.val)⟩) ++
        transcript m es := by
  induction q generalizing a t with
  | zero => simp [readBurst]
  | succ q ih =>
    rw [List.ofFn_succ]
    simp [readBurst, transcript, Access.record, Function.update_eq_self, ih,
      Nat.add_assoc, Nat.add_comm 1]

end TeamRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSortingRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMMemory RAMSort RAMSerialization

variable {w h d : ℕ}

/-- Parse bounded emitted records on the initial wires. The optional value marks padding. -/
def wire (x : ℕ → Option (WordRecord w)) (i : ℕ) : OrderedSlot (Word w) :=
  ⟨(x i).map WordRecord.record⟩

/-- All active records in the finite physical input before sorting. -/
def occupied (b : ℕ) (x : ℕ → Option (WordRecord w)) : List (RAMMemory.Record (Word w)) :=
  (List.ofFn (block b 0 (wire x))).filterMap OrderedSlot.record

/-- A four-word probe is representable if its address, doubled address with a phase bit,
and logical tick fit the physical word. The before/after payloads already have this width. -/
def ProbeFits (r : TeamRecords.Record (Word w)) : Prop :=
  2 * r.address + 1 < 2^w ∧ r.tick < 2^w

/-- The physical pair to emit into the sorting buffer for a single bounded probe. -/
def wordPair (r : TeamRecords.Record (Word w)) (hr : ProbeFits r) : List (WordRecord w) :=
  [WordRecord.ofRecord (TeamRecords.inputRecord r)
      ⟨by have := hr.1; change r.address < 2^w; omega, hr.2,
        by have := hr.1; change 2 * r.address < 2^w; omega⟩,
    WordRecord.ofRecord (TeamRecords.outputRecord r)
      ⟨by have := hr.1; change r.address < 2^w; omega, hr.2, hr.1⟩]

/-- Reading the serialized pair produces precisely the two chronological memory records. -/
theorem wordPair_decode (r : TeamRecords.Record (Word w)) (hr : ProbeFits r) :
    (wordPair r hr).map WordRecord.record = TeamRecords.pair r := rfl

/-- One extra address bit suffices for the phase ordinal of both physical records. -/
theorem doubledAddress_fits {address : ℕ} (ha : address < 2^w) :
    2*address+1 < 2^(w+1) := by rw [pow_succ]; omega

theorem sortedFlat (x : ℕ → Option (WordRecord w)) :
    RAMBoundary.flat (sortedBlock h d (wire x)) =
      (List.ofFn (sort (h+d) true (block (h+d) 0 (wire x)))).map OrderedSlot.record := by
  let y := runPhases (h+d) (wire x)
  have eq := flatten_ofFn_blocks h d (fun i => (y i).record)
  calc
    _ = List.ofFn (block (h+d) 0 (fun i => (y i).record)) := eq
    _ = (List.ofFn (block (h+d) 0 y)).map OrderedSlot.record := by rw [List.map_ofFn]; rfl
    _ = _ := by simp only [y, block_runPhases, Nat.zero_mod, decide_true]

/-- The old bitonic memory verifier on read/write pairs accepts precisely the unique
companion-paper path transcript. Local checks also force all sorting and boundary messages. -/
theorem pairedMemory_iff_transcript (x : ℕ → Option (WordRecord w)) (m : MemoryMessages h d w)
    {es : List (TeamRecords.Access (Word w))} {rs : List (TeamRecords.Record (Word w))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied (h+d) x)) :
    (∀ v, MemoryAt m v (block h v.val (wire x))) ↔
      m = actualMemoryMessages h d (wire x) ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
  let ys := List.ofFn (sort (h+d) true (block (h+d) 0 (wire x)))
  let zs := ys.map OrderedSlot.record
  have hz : zs.Pairwise fun a b => paddedKey a ≤ paddedKey b := by
    apply List.pairwise_map.mpr
    exact List.pairwise_ofFn.mpr fun _ _ hij => paddedKey_mono (sort_monotone _ _ hij.le)
  have hperm : (rs.flatMap TeamRecords.pair).Perm (zs.filterMap id) := by
    have hs := (sort_perm (h+d) true (block (h+d) 0 (wire x))).symm.filterMap OrderedSlot.record
    simpa only [zs, ys, List.filterMap_map, Function.id_comp] using hp.trans hs
  have hchron := TeamRecords.pair_chronological (TeamRecords.chronological_of_matches he ht)
  have hzread := predecessorCheck_iff_readsCorrect hperm hchron (addressSorted_of_padded_sort hperm hchron hz)
  rw [memoryAt_iff, sortedFlat]
  exact and_congr_right' <| (paddedCheck_iff_filter hz none).trans <| hzread.trans <|
    (TeamRecords.memoryCheck_pair rs _).trans (TeamRecords.memoryCheck_iff_transcript he _)

/-- All true exchange records fit the physical words because comparisons only move complete
input slots. This includes every last-slot boundary record. -/
theorem actualFits (x : ℕ → Option (WordRecord w)) :
    (actualMemoryMessages h d (wire x)).FitsWord := by
  let P (s : OrderedSlot (Word w)) := ∀ t ∈ s.record, RecordFitsWord t
  have hx : ∀ i, P (wire x i) := by
    intro i t ht
    change (x i).map WordRecord.record = some t at ht
    obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ⟨z.address.isLt, z.startCost.isLt, z.ordinal.isLt⟩
  exact ⟨fun l v i => actual_sortSends_preserves _ _ hx l v i,
    fun j => runPhases_preserves _ hx _⟩

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProbeWordCast
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM TeamRecords

variable {w : ℕ}

/-- Extend a little-endian logical word by one zero high bit. -/
def widen (a : Word w) : Word (w + 1) :=
  ⟨a.val, a.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ w))⟩

/-- Widening preserves distinct word values. -/
theorem widen.injective : Function.Injective (widen (w := w)) :=
  fun _ _ h => Fin.ext (congrArg (fun a : Word (w + 1) => a.val) h)

/-- Change only the payload width of a four-word probe record. -/
def widenRecord (r : Record (Word w)) : Record (Word (w + 1)) :=
  ⟨r.address, r.tick, widen r.before, widen r.after⟩

/-- Zero-extend the optional write of an access. A read stays a read. -/
def widenAccess (e : Access (Word w)) : Access (Word (w + 1)) :=
  ⟨e.address, e.tick, e.write.map widen⟩

/-- Bounded logical addresses and ticks fit the physical pair, including its phase bit. -/
theorem probeFits_widenRecord (r : Record (Word w)) (ha : r.address < 2^w)
    (ht : r.tick < 2^w) : TeamTapeSorting.ProbeFits (widenRecord r) :=
  ⟨TeamTapeSorting.doubledAddress_fits ha,
   ht.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ w))⟩

theorem widen_record (e : Access (Word w)) (a : Word w) :
    widenRecord (e.record a) = (widenAccess e).record (widen a) := by
  rcases e with ⟨_, _, write⟩
  cases write <;> rfl

/-- Widening all records agrees with executing the widened accesses from widened memory. -/
theorem widen_transcript (m : ℕ → Word w) (es : List (Access (Word w))) :
    (transcript m es).map widenRecord = transcript (widen ∘ m) (es.map widenAccess) := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, transcript, ih, widen_record, Function.comp_apply]
    congr 2
    rw [Function.comp_update]
    change Function.update (widen ∘ m) e.address (widen (e.record (m e.address)).after) =
      Function.update (widen ∘ m) e.address ((widenAccess e).record (widen (m e.address))).after
    rw [← widen_record]
    rfl

/-- All four fields of the original record are recovered uniquely from the widened record. -/
theorem widenRecord_injective : Function.Injective (widenRecord (w := w)) := by
  rintro ⟨a, t, b, c⟩ ⟨a', t', b', c'⟩ h
  obtain ⟨rfl, rfl, hb, hc⟩ := Record.mk.inj h
  obtain rfl := widen.injective hb
  obtain rfl := widen.injective hc
  rfl

/-- Widening the path and its guesses preserves the local instruction checks on every probe. -/
theorem matches_widen {es : List (Access (Word w))} {rs : List (Record (Word w))}
    (h : Matches es rs) : Matches (es.map widenAccess) (rs.map widenRecord) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    refine .cons ?_ ih
    exact (congrArg widenRecord h).trans (widen_record _ _)

/-- Access extension preserves the entire sequence of timestamp-address keys. -/
theorem timed_widen_iff (es : List (Access (Word w))) :
    Timed (es.map widenAccess) ↔ Timed es := by
  simp only [Timed, List.map_map]
  rfl

/-- From initially zero memory, validity of a full probe transcript is reflected by extension. -/
theorem widen_transcript_iff (rs : List (Record (Word w))) (es : List (Access (Word w))) :
    rs.map widenRecord = transcript (fun _ => 0) (es.map widenAccess) ↔
      rs = transcript (fun _ => 0) es := by
  have hzero : widen ∘ (fun _ : ℕ => (0 : Word w)) = fun _ => 0 := rfl
  rw [← hzero, ← widen_transcript]
  exact (List.map_injective_iff.mpr widenRecord_injective).eq_iff

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Integral bit count at a real exponent. -/
noncomputable def width (n : ℕ) (e : ℝ) : ℕ := ⌊(n : ℝ) ^ e⌋₊

/-- Width of each processor's literal. -/
noncomputable def literal (α : ℝ) (n : ℕ) : ℕ := width n (1 - α / 3)

/-- Direct physical width from each processor to its counterpart on another team. -/
noncomputable def link (ξ : ℝ) (R n : ℕ) : ℕ := width n (1 - ξ) / R

/-- One processor's time block in the proof of Lemma 7.1. -/
noncomputable def block (ξ : ℝ) (n : ℕ) : ℕ := width n (1 - ξ / 3)

/-- Rounded binary logarithm for address lengths and fixed powers of index overhead. -/
noncomputable def logWidth (r n : ℕ) : ℕ := ⌈Real.logb 2 (2 * (n : ℝ) * r)⌉₊

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSorting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSorting

open VPVNP RAMSort

/-- Power-of-two padding requires strictly fewer than twice the original number of blocks. -/
theorem padding_lt_twice {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r < 2 * r := by
  by_cases he : r = 1
  · simp [he]
  · have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (show 1 < r by omega)
    rw [Nat.pred_eq_sub_one] at hpred
    have hpos := Nat.clog_pos (b := 2) (by decide) (show 1 < r by omega)
    have h : Nat.clog 2 r = (Nat.clog 2 r - 1) + 1 := by omega
    calc
      _ = 2 ^ ((Nat.clog 2 r - 1) + 1) := congrArg (2 ^ ·) h
      _ = 2 ^ (Nat.clog 2 r - 1) * 2 := Nat.pow_succ ..
      _ < 2 * r := by omega

/-- Processor that owns a block. Padding block `r+j` is handled by processor `j`. -/
def owner {r : ℕ} (hr : 0 < r) (v : Fin (2 ^ Nat.clog 2 r)) : Fin r :=
  if hv : v.val < r then ⟨v.val, hv⟩
  else ⟨v.val - r, by have := v.isLt; have := padding_lt_twice hr; omega⟩

section BoundaryChecks

open TeamRecords

variable {Word : Type*} [Zero Word]

end BoundaryChecks

end TeamSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAdmissibleRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- A single processor-length threshold covers every batch in the stated range. -/
def AdmissibleRange (ω : ℝ) (p : ℕ → ℕ → Prop) :=
  ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → p n r

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBlocks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Team

open VPVNP.RAMBuckets (cost cost_append cost_eq_zero_iff)

variable {α : Type*}

/-- Take the longest prefix whose total charge fits the available ticks. -/
def splitBlock (burst : α → ℕ) : ℕ → List α → List α × List α
  | _, [] => ([], [])
  | h, a :: xs => if 1 + burst a ≤ h then
      let rest := splitBlock burst (h - (1 + burst a)) xs
      (a :: rest.1, rest.2)
    else ([], a :: xs)

/-- A processor executes its prefix in full, handing off only when the next call would overflow. -/
def MaximalBlock (burst : α → ℕ) (h : ℕ) (front tail : List α) : Prop :=
  cost burst front ≤ h ∧ ∀ a xs, tail = a :: xs → h < cost burst front + (1 + burst a)

/-- Splitting a block preserves the path and meets both local handoff tests. -/
theorem splitBlock_spec (burst : α → ℕ) (h : ℕ) (xs : List α) :
    let p := splitBlock burst h xs
    p.1 ++ p.2 = xs ∧ MaximalBlock burst h p.1 p.2 := by
  induction xs generalizing h with
  | nil => exact ⟨rfl, Nat.zero_le _, by simp [splitBlock]⟩
  | cons a xs ih =>
    by_cases fits : 1 + burst a ≤ h
    · simp only [splitBlock, fits, ↓reduceIte, List.cons_append]
      obtain ⟨hf, hc, ht⟩ := ih (h - (1 + burst a))
      refine ⟨congrArg (List.cons a) hf, ?_, ?_⟩
      · simp only [cost]; omega
      · intro b ys hy
        have := ht b ys hy
        simp only [cost]; omega
    · simp only [splitBlock, fits, ↓reduceIte, List.nil_append]
      refine ⟨trivial, Nat.zero_le _, ?_⟩
      intro b ys e
      cases e
      simpa only [cost, Nat.zero_add] using Nat.lt_of_not_ge fits

/-- The local handoff tests force the split, including at a halt or an exact boundary. -/
theorem MaximalBlock.eq_splitBlock {burst : α → ℕ} {h : ℕ} {front tail : List α}
    (valid : MaximalBlock burst h front tail) :
    splitBlock burst h (front ++ tail) = (front, tail) := by
  induction front generalizing h with
  | nil =>
    cases tail with
    | nil => rfl
    | cons a xs =>
      have stop := valid.2 a xs rfl
      simp only [cost, Nat.zero_add] at stop
      simp [splitBlock, Nat.not_le.mpr stop]
  | cons a front ih =>
    obtain ⟨bound, stop⟩ := valid
    simp only [cost] at bound stop
    have fits : 1 + burst a ≤ h := by omega
    have tailValid : MaximalBlock burst (h - (1 + burst a)) front tail := by
      refine ⟨by omega, ?_⟩
      intro b ys eq
      have := stop b ys eq
      omega
    simp [splitBlock, fits, ih tailValid]

/-- A nonhalting handoff leaves at most the maximum burst length unused. -/
theorem MaximalBlock.idle_le {burst : α → ℕ} {h maxBurst : ℕ} {front tail : List α}
    (valid : MaximalBlock burst h front tail) (hne : tail ≠ [])
    (bounded : ∀ a ∈ tail, burst a ≤ maxBurst) : h - cost burst front ≤ maxBurst := by
  cases tail with
  | nil => contradiction
  | cons a xs =>
    have hs := valid.2 a xs rfl
    have hb := bounded a (List.mem_cons_self ..)
    omega

/-- Partition a path among consecutive processors, filling empty blocks after a halt. -/
def teamBlocks (burst : α → ℕ) (h : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | r + 1, xs => let p := splitBlock burst h xs
                 p.1 :: teamBlocks burst h r p.2

/-- The local stop rule holds at every processor boundary. -/
def ValidBlocks (burst : α → ℕ) (h : ℕ) : List (List α) → Prop
  | [] => True
  | front :: rest => MaximalBlock burst h front rest.flatten ∧ ValidBlocks burst h rest

@[simp] theorem teamBlocks_length (burst : α → ℕ) (h r : ℕ) (xs : List α) :
    (teamBlocks burst h r xs).length = r := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => simp [teamBlocks, ih]

/-- Every path below the effective tick capacity fits, with all private choices preserved. -/
theorem teamBlocks_spec (burst : α → ℕ) (h maxBurst r : ℕ) (xs : List α)
    (bounded : ∀ a ∈ xs, burst a ≤ maxBurst) (cap : cost burst xs ≤ r * (h - maxBurst)) :
    (teamBlocks burst h r xs).flatten = xs ∧ ValidBlocks burst h (teamBlocks burst h r xs) := by
  induction r generalizing xs with
  | zero =>
    have he := (cost_eq_zero_iff burst xs).mp (by simpa using cap)
    subst xs; exact ⟨rfl, trivial⟩
  | succ r ih =>
    let p := splitBlock burst h xs
    obtain ⟨hflat, hblock⟩ : p.1 ++ p.2 = xs ∧ MaximalBlock burst h p.1 p.2 := splitBlock_spec ..
    have htail (a) (ha : a ∈ p.2) : burst a ≤ maxBurst :=
      bounded a (hflat ▸ List.mem_append_right _ ha)
    have restCap : cost burst p.2 ≤ r * (h - maxBurst) := by
      by_cases empty : p.2 = []
      · simp [empty, cost]
      · have idle := hblock.idle_le empty htail
        have total : cost burst p.1 + cost burst p.2 = cost burst xs := by rw [← cost_append, hflat]
        rw [Nat.succ_mul] at cap
        omega
    obtain ⟨flat, valid⟩ := ih p.2 htail restCap
    change p.1 ++ (teamBlocks burst h r p.2).flatten = xs ∧
      MaximalBlock burst h p.1 (teamBlocks burst h r p.2).flatten ∧ _
    rw [flat]; exact ⟨hflat, hblock, valid⟩

/-- The boundary tests uniquely recover the partition from its full path. -/
theorem ValidBlocks.eq_teamBlocks {burst : α → ℕ} {h : ℕ} {blocks : List (List α)}
    (valid : ValidBlocks burst h blocks) : teamBlocks burst h blocks.length blocks.flatten = blocks := by
  induction blocks with
  | nil => rfl
  | cons front rest ih =>
    obtain ⟨hb, hr⟩ := valid
    simp [teamBlocks, hb.eq_splitBlock, ih hr]

/-- Existence and uniqueness of the team schedule at the tick bound of Lemma 7.1. -/
theorem existsUnique_teamBlocks (burst : α → ℕ) (h maxBurst r : ℕ) (xs : List α)
    (bounded : ∀ a ∈ xs, burst a ≤ maxBurst) (cap : cost burst xs ≤ r * (h - maxBurst)) :
    ∃! blocks : List (List α), blocks.length = r ∧ blocks.flatten = xs ∧ ValidBlocks burst h blocks := by
  refine ⟨teamBlocks burst h r xs, ⟨teamBlocks_length .., teamBlocks_spec burst h maxBurst r xs bounded cap⟩, ?_⟩
  rintro bs ⟨hlen, hflat, valid⟩
  simpa [hlen, hflat] using valid.eq_teamBlocks.symm

/-- Multiplying local path weights in execution order preserves the global path weight. -/
theorem prod_block_weights {M : Type*} [Monoid M] (weight : α → M)
    {blocks : List (List α)} {xs : List α} (flat : blocks.flatten = xs) :
    (blocks.map (fun block => (block.map weight).prod)).prod = (xs.map weight).prod := by
  subst xs
  induction blocks with
  | nil => rfl
  | cons front rest ih => simp [ih]

end Team

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTranscript
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTranscript

open Filter VPVNP

variable {Word A : Type*}

/-- Extra ticks charged for subroutine input. -/
def Action.extra : Action Word → ℕ
  | .ordinary _ => 0
  | .burst _ q => q

/-- Records emitted by an instruction starting at a given tick. -/
def Action.accesses (t : ℕ) : Action Word → List (TeamRecords.Access Word)
  | .ordinary none => []
  | .ordinary (some (a, v)) => [⟨a, t, v⟩]
  | .burst a q => TeamRecords.readBurst a t q

theorem burst_bounds (a t q : ℕ) :
    let es := TeamRecords.readBurst (Word := Word) a t q
    es.length = q ∧ es.Pairwise (fun e f => e.tick < f.tick) ∧
      ∀ e ∈ es, t ≤ e.tick ∧ e.tick < t + q := by
  induction q generalizing a t with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    obtain ⟨hlen, hp, hb⟩ := ih (a + 1) (t + 1)
    simp only [TeamRecords.readBurst, List.length_cons, hlen, List.pairwise_cons, true_and]
    refine ⟨⟨fun e he => (hb e he).1, hp⟩, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · have := hb e he; omega

theorem action_bounds (t : ℕ) (x : Action Word) :
    (x.accesses t).length ≤ 1 + x.extra ∧
    (x.accesses t).Pairwise (fun e f => e.tick < f.tick) ∧
    ∀ e ∈ x.accesses t, t ≤ e.tick ∧ e.tick < t + (1 + x.extra) := by
  cases x with
  | ordinary p =>
    cases p with
    | none => simp [Action.accesses, Action.extra]
    | some p => obtain ⟨a, v⟩ := p; simp [Action.accesses, Action.extra]
  | burst a q =>
    obtain ⟨hlen, hp, hb⟩ := burst_bounds (Word := Word) a t q
    refine ⟨by simp [Action.accesses, Action.extra, hlen], hp, ?_⟩
    intro e he
    have ⟨hlo, hhi⟩ := hb e he
    exact ⟨hlo, by simp only [Action.extra]; omega⟩

/-- Chronological probes of a path, with the actual one-plus-burst tick charges. -/
def probes (action : A → Action Word) : ℕ → List A → List (TeamRecords.Access Word)
  | _, [] => []
  | t, x :: xs => (action x).accesses t ++ probes action (t + (1 + (action x).extra)) xs

/-- A path produces at most one record per charged tick. Its occupied slots are
strictly increasing in time, including when consecutive instructions share an address. -/
theorem probes_spec (action : A → Action Word) (t : ℕ) (xs : List A) :
    let es := probes action t xs
    es.length ≤ RAMBuckets.cost (fun x => (action x).extra) xs ∧
      es.Pairwise (fun e f => e.tick < f.tick) ∧ ∀ e ∈ es, t ≤ e.tick := by
  induction xs generalizing t with
  | nil => simp [probes, RAMBuckets.cost]
  | cons x xs ih =>
    have ⟨hlen, horder, htime⟩ := action_bounds t (action x)
    have ⟨hrest, horder', htime'⟩ := ih (t + (1 + (action x).extra))
    simp only [probes, List.length_append, RAMBuckets.cost, List.pairwise_append]
    refine ⟨Nat.add_le_add hlen hrest, ⟨horder, horder', fun e he f hf =>
      (htime e he).2.trans_le (htime' f hf)⟩, ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (htime e he).1
    · exact (Nat.le_add_right ..).trans (htime' _ he)

/-- All prescribed inputs are written at time zero. Logical instructions start at one. -/
def accesses (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    List (TeamRecords.Access Word) := TeamRecords.initialization S header ++ probes action 1 xs

/-- The chronology required by the adjacent-record test follows from the path clock. -/
theorem accesses_timed (action : A → Action Word) (S : ℕ) (header : ℕ → Word) (xs : List A) :
    TeamRecords.Timed (accesses action S header xs) := by
  have ⟨_, ho, hpos⟩ := probes_spec action 1 xs
  apply TeamRecords.timed_initialization _ hpos
  exact List.pairwise_map.mpr (ho.imp fun h => Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

end TeamTranscript

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamRAM
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRAM

open VPVNP
open VPVNP.BurstRAM (Word Memory)

variable {w : ℕ} {S : Type*}

/-- Coefficient weight of a single local choice. -/
def Sign.value : Sign → ℤ
  | .plus => 1
  | .minus => -1
  | .zero => 0

/-- Once the local words have been checked, instruction replay recovers the native
accepting path with its private choice identities. -/
theorem execute_iff {P : S → Instr w S} {s : S} {m : Memory w} {bits : List (List Bool)}
    {es : List (Event w)} : execute P s m bits = some es ↔
      Local P s es ∧ Correct m es ∧ es.map Event.choices = bits := by
  refine ⟨execute_spec, ?_⟩
  rintro ⟨hl, hc, rfl⟩
  induction es generalizing s m with
  | nil => simp [execute, (show P s = .accept from hl)]
  | cons e es ih =>
    obtain ⟨ha, next, hn, hl'⟩ := hl
    obtain ⟨he, hc'⟩ := hc
    rcases e with ⟨act, vs, bits, sign⟩
    change vs = previous m act at he
    subst vs
    simp [execute, ha, hn, ih hl' hc']

/-- Read the claimed old words out of each instruction's portion of a chronological record
array. No previous-word claim can be dropped even when the instruction writes. -/
def Claims : ℕ → List (Event w) → List (TeamRecords.Record (Word w)) → Prop
  | _, [], rs => rs = []
  | t, e :: es, rs =>
    let k := (e.action.accesses t).length
    (rs.take k).map TeamRecords.Record.before = e.old ∧
      Claims (t + (1 + e.action.extra)) es (rs.drop k)

theorem transcript_action (m : Memory w) (t : ℕ) (act : TeamTranscript.Action (Word w))
    (tail : List (TeamRecords.Access (Word w))) :
    ∃ rs : List (TeamRecords.Record (Word w)), rs.length = (act.accesses t).length ∧
      rs.map TeamRecords.Record.before = previous m act ∧
      TeamRecords.transcript m (act.accesses t ++ tail) =
        rs ++ TeamRecords.transcript (afterAction m act) tail := by
  cases act with
  | ordinary p =>
    cases p with
    | none => exact ⟨[], rfl, rfl, rfl⟩
    | some p =>
      obtain ⟨a, v⟩ := p
      cases v with
      | none =>
        refine ⟨[⟨a, t, m a, m a⟩], rfl, rfl, ?_⟩
        simp [TeamTranscript.Action.accesses, TeamRecords.transcript, TeamRecords.Access.record,
          afterAction, Function.update_eq_self]
      | some v => exact ⟨[⟨a, t, m a, v⟩], rfl, rfl, rfl⟩
  | burst a q =>
    refine ⟨_, ?_, ?_, TeamRecords.transcript_readBurst m a t q tail⟩
    · simp only [List.length_ofFn, TeamTranscript.Action.accesses]
      induction q generalizing a t with
      | zero => rfl
      | succ q ih => simp [TeamRecords.readBurst, ← ih]
    · rw [List.map_ofFn]; rfl

/-- Testing the fetched old-word lists against the canonical records recovers exactly
the adaptive chronological memory condition. -/
theorem claims_transcript_iff (m : Memory w) (t : ℕ) (es : List (Event w)) :
    Claims t es (TeamRecords.transcript m (TeamTranscript.probes Event.action t es)) ↔ Correct m es := by
  induction es generalizing t m with
  | nil => simp [Claims, Correct, TeamTranscript.probes, TeamRecords.transcript]
  | cons e es ih =>
    obtain ⟨rs, hlen, hwords, heq⟩ := transcript_action m t e.action
      (TeamTranscript.probes Event.action (t + (1 + e.action.extra)) es)
    simp only [TeamTranscript.probes, Claims, Correct, heq, ← hlen,
      List.take_left, List.drop_left, hwords, ih, eq_comm]

end TeamRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamRAM
open BurstRAM (Word)
open scoped BigOperators Classical

/-- The machine, initial state, and the actual consecutive word header. -/
structure MachineInput (w : ℕ) (S : Type*) where
  /-- Fixed semantic instruction table. -/
  program : S → Instr w S
  /-- Initial control and registers. -/
  start : S
  /-- Number of occupied input addresses. -/
  inputSize : ℕ
  /-- Initial data at those addresses. -/
  header : ℕ → Word w

/-- Independent resource bounds on a chronological trace. -/
structure Within {w : ℕ} (ticks burst privateClock : ℕ) (es : List (Event w)) : Prop where
  /-- Total charged ticks, one plus the burst length at each call. -/
  cost : RAMBuckets.cost (fun e => e.action.extra) es ≤ ticks
  /-- Maximum number of consecutive addressed words read by a private routine. -/
  length : ∀ e ∈ es, e.action.extra ≤ burst
  /-- Maximum number of binary transitions on any instruction's exact private tape. -/
  choices : ∀ e ∈ es, e.choices.length ≤ privateClock

variable {w : ℕ} {S : Type*}

/-- Genuine accepting paths, retaining the individual private branch strings.
Every old word comes from execution on the real mutable external memory. -/
abbrev NativePath (M : MachineInput w S) (ticks burst privateClock : ℕ) :=
  { es : List (Event w) // execute M.program M.start (RAMMemory.initialMemory M.inputSize M.header)
      (es.map Event.choices) = some es ∧ Within ticks burst privateClock es }

abbrev Tapes (ticks clock : ℕ) :=
  { bs : List (List Bool) // bs.length ≤ ticks ∧ ∀ b ∈ bs, b.length ≤ clock }

theorem tapesFinite (ticks clock : ℕ) : Finite (Tapes ticks clock) := by
  let Short := {b : List Bool // b.length ≤ clock}
  let : Finite Short := List.finite_length_le Bool clock
  let : Finite {bs : List Short // bs.length ≤ ticks} := List.finite_length_le Short ticks
  let code (bs : Tapes ticks clock) : {s : List Short // s.length ≤ ticks} :=
    ⟨bs.val.attachWith _ bs.property.2, List.length_attachWith.le.trans bs.property.1⟩
  apply Finite.of_injective code
  intro b c he
  apply Subtype.ext
  simpa [code,Short] using congrArg (fun s : {s : List Short // s.length ≤ ticks} => s.val.map Subtype.val) he

/-- Every accepted trace is uniquely indexed by its actual chronological choice blocks. -/
instance finiteNativePath (M : MachineInput w S) (ticks burst clock : ℕ) :
    Finite (NativePath M ticks burst clock) := by
  let := tapesFinite ticks clock
  let tape (p : NativePath M ticks burst clock) : Tapes ticks clock := ⟨p.val.map Event.choices, by
    constructor
    · rw [List.length_map]; have h := p.property.2.cost; rw [RAMBuckets.cost_eq_length_add_probes] at h; omega
    · intro b hb; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb; exact p.property.2.choices e he⟩
  apply Finite.of_injective tape
  intro p q he
  apply Subtype.ext
  have ht : p.val.map Event.choices = q.val.map Event.choices := congrArg Subtype.val he
  have hx := p.property.1
  rw [ht,q.property.1] at hx
  exact Option.some.inj hx.symm

/-- The paper's weight on an accepting path, multiplying only the actual instruction signs. -/
def pathWeight (es : List (Event w)) : ℤ := (es.map (Sign.value ∘ Event.sign)).prod

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.QuantumFactoring.GateSemantics
section

namespace OAI

section

namespace ExactQuantumFactoring
open scoped BigOperators

def notPerm : Equiv.Perm (Basis 1) where
  toFun x := ![!x 0]
  invFun x := ![!x 0]
  left_inv x := by ext i; fin_cases i; simp
  right_inv x := by ext i; fin_cases i; simp

def cnotPerm : Equiv.Perm (Basis 2) where
  toFun x := ![x 0, Bool.xor (x 0) (x 1)]
  invFun x := ![x 0, Bool.xor (x 0) (x 1)]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

def toffoliPerm : Equiv.Perm (Basis 3) where
  toFun x := ![x 0, x 1, Bool.xor (x 2) (x 0 && x 1)]
  invFun x := ![x 0, x 1, Bool.xor (x 2) (x 0 && x 1)]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

end ExactQuantumFactoring

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackPrograms
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
open Turing.TM2 StateTransition

inductive Program (K : Type) where
  | skip
  | push (k : K) (b : Bool)
  | seq (p q : Program K)
  | cases (k : K) (nil ff tt : Program K)
  | loop (k : K) (ff tt : Program K)

def Node {K : Type} : Program K → Type
  | .skip | .push _ _ => Unit
  | .seq p q => Node p ⊕ Node q
  | .cases _ a b c => Unit ⊕ (Node a ⊕ (Node b ⊕ Node c))
  | .loop _ b c => Unit ⊕ (Node b ⊕ Node c)

noncomputable instance nodeFintype {K : Type} (p : Program K) : Fintype (Node p) := by
  induction p with
  | skip => exact inferInstanceAs (Fintype Unit)
  | push => exact inferInstanceAs (Fintype Unit)
  | seq p q hp hq => letI := hp; letI := hq; exact inferInstanceAs (Fintype (Node p ⊕ Node q))
  | cases k a b c ha hb hc =>
    letI := ha; letI := hb; letI := hc
    exact inferInstanceAs (Fintype (Unit ⊕ (Node a ⊕ (Node b ⊕ Node c))))
  | loop k b c hb hc =>
    letI := hb; letI := hc
    exact inferInstanceAs (Fintype (Unit ⊕ (Node b ⊕ Node c)))

abbrev Store (K : Type) := K → List Bool

inductive Runs {K : Type} [DecidableEq K] : Program K → Store K → Store K → ℕ → Prop
  | skip (s) : Runs .skip s s 1
  | push (s) (k) (b) : Runs (.push k b) s (Function.update s k (b :: s k)) 1
  | seq {p q s t u a b} : Runs p s t a → Runs q t u b → Runs (.seq p q) s u (b+a)
  | cases_nil {k p q r s t a} : s k=[] → Runs p s t a → Runs (.cases k p q r) s t (a+1)
  | cases_false {k p q r s t xs a} : s k=false::xs →
      Runs q (Function.update s k xs) t a → Runs (.cases k p q r) s t (a+1)
  | cases_true {k p q r s t xs a} : s k=true::xs →
      Runs r (Function.update s k xs) t a → Runs (.cases k p q r) s t (a+1)
  | loop_nil {k p q s} : s k=[] → Runs (.loop k p q) s s 1
  | loop_false {k p q s t u xs a b} : s k=false::xs →
      Runs p (Function.update s k xs) t a → Runs (.loop k p q) t u b →
      Runs (.loop k p q) s u (b+a+1)
  | loop_true {k p q s t u xs a b} : s k=true::xs →
      Runs q (Function.update s k xs) t a → Runs (.loop k p q) t u b →
      Runs (.loop k p q) s u (b+a+1)

def singletonStore {K : Type} [DecidableEq K] (k : K) (v : List Bool) : Store K :=
  Function.update (fun _ => []) k v

end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackLists
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {K : Type} [DecidableEq K]

/-- Reverse one stack onto another, preserving all symbols. -/
def reverseMove (a b : K) : Program K := .loop a (.push b false) (.push b true)
def clear (a : K) : Program K := .loop a .skip .skip

def duplicateReverse (a b t : K) : Program K :=
  .seq (.loop a (.seq (.push b false) (.push t false))
    (.seq (.push b true) (.push t true))) (reverseMove t a)

lemma clear_runs (a : K) (s : Store K) :
    Runs (clear a) s (Function.update s a []) (2*(s a).length+1) := by
  generalize hs : s a=xs at *
  induction xs generalizing s with
  | nil =>
    have he : Function.update s a []=s := by rw [←hs,Function.update_eq_self]
    rw [he]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    have ht : Function.update s a xs a=xs := by simp
    have hh := ih (Function.update s a xs) ht
    cases x
    · have hr := Runs.loop_false hs (Runs.skip (Function.update s a xs)) hh
      convert hr using 1 <;> first | rfl | simp only [Function.update_idem]
    · have hr := Runs.loop_true hs (Runs.skip (Function.update s a xs)) hh
      convert hr using 1 <;> first | rfl | simp only [Function.update_idem]

lemma reverseMove_runs (a b : K) (hab : a≠b) (s : Store K) :
    Runs (reverseMove a b) s
      (Function.update (Function.update s a []) b ((s a).reverse++s b))
      (2*(s a).length+1) := by
  generalize hs : s a=xs at *
  induction xs generalizing s with
  | nil =>
    have he : Function.update (Function.update s a []) b ([].reverse++s b)=s := by
      rw [List.reverse_nil,List.nil_append,←hs,Function.update_eq_self,Function.update_eq_self]
    rw [he]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let t := Function.update s a xs
    let u := Function.update t b (x::t b)
    have hua : u a=xs := by simp [u,t,hab]
    have htail := ih u hua
    have body : Runs (.push b x) t u 1 := Runs.push _ _ _
    have hr : Runs (reverseMove a b) s
        (Function.update (Function.update u a []) b (xs.reverse++u b)) (2*xs.length+1+1+1) := by
      cases x
      · exact Runs.loop_false (a:=1) (b:=2*xs.length+1) hs body htail
      · exact Runs.loop_true (a:=1) (b:=2*xs.length+1) hs body htail
    convert hr using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;>
      simp_all [u,t,Function.update,List.reverse_cons,List.append_assoc]

lemma duplicateReverse_loop_runs (a b t : K) (hab : a≠b) (hat : a≠t) (hbt : b≠t)
    (s : Store K) :
    Runs (.loop a (.seq (.push b false) (.push t false))
      (.seq (.push b true) (.push t true))) s
      (Function.update (Function.update (Function.update s a []) b ((s a).reverse++s b))
        t ((s a).reverse++s t)) (3*(s a).length+1) := by
  generalize hs : s a=xs at *
  induction xs generalizing s with
  | nil =>
    have he : Function.update (Function.update (Function.update s a []) b ([].reverse++s b))
        t ([].reverse++s t)=s := by
      rw [List.reverse_nil,List.nil_append,List.nil_append,←hs,Function.update_eq_self,
        Function.update_eq_self,Function.update_eq_self]
    rw [he]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let u := Function.update s a xs
    let w := Function.update u b (x::u b)
    let v := Function.update w t (x::w t)
    have hva : v a=xs := by simp [v,w,u,hab,hat]
    have htail := ih v hva
    have body : Runs (.seq (.push b x) (.push t x)) u v 2 :=
      Runs.seq (Runs.push _ _ _) (Runs.push _ _ _)
    have hr : Runs (.loop a (.seq (.push b false) (.push t false))
      (.seq (.push b true) (.push t true))) s
      (Function.update (Function.update (Function.update v a []) b (xs.reverse++v b))
        t (xs.reverse++v t)) (3*xs.length+1+2+1) := by
      cases x
      · exact Runs.loop_false (a:=2) (b:=3*xs.length+1) hs body htail
      · exact Runs.loop_true (a:=2) (b:=3*xs.length+1) hs body htail
    convert hr using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
    funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht : k=t <;>
      simp_all [v,w,u,Function.update,List.reverse_cons,List.append_assoc]

lemma duplicateReverse_runs (a b t : K) (hab : a≠b) (hat : a≠t) (hbt : b≠t)
    (s : Store K) (ht : s t=[]) :
    Runs (duplicateReverse a b t) s (Function.update s b ((s a).reverse++s b))
      (5*(s a).length+2) := by
  let v := Function.update (Function.update (Function.update s a []) b ((s a).reverse++s b))
    t ((s a).reverse++s t)
  have hr := reverseMove_runs t a hat.symm v
  have hh := Runs.seq (duplicateReverse_loop_runs a b t hab hat hbt s) hr
  change Runs (.seq _ _) _ _ _
  convert hh using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
  · funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht' : k=t <;>
      simp_all [v,Function.update]
  · simp only [v,Function.update_self,ht,List.append_nil,List.length_reverse]; omega

end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackProcedures
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {K : Type} [DecidableEq K]

lemma Runs.length_le {p : Program K} {s t : Store K} {c : ℕ} (h : Runs p s t c) (k : K) :
    (t k).length ≤ (s k).length+c := by
  induction h with
  | skip s => omega
  | push s a b =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self,List.length_cons]; omega
    · simp only [Function.update_of_ne hk]; omega
  | seq hp hq ip iq => omega
  | cases_nil hs hr ih => omega
  | @cases_false a p q r s t xs c hs hr ih =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self] at ih; rw [hs,List.length_cons]; omega
    · simp only [Function.update_of_ne hk] at ih; omega
  | @cases_true a p q r s t xs c hs hr ih =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self] at ih; rw [hs,List.length_cons]; omega
    · simp only [Function.update_of_ne hk] at ih; omega
  | loop_nil hs => omega
  | @loop_false a p q s t u xs c d hs hp hq ip iq =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self] at ip; rw [hs,List.length_cons]; omega
    · simp only [Function.update_of_ne hk] at ip; omega
  | @loop_true a p q s t u xs c d hs hp hq ip iq =>
    by_cases hk : k=a
    · subst k; simp only [Function.update_self] at ip; rw [hs,List.length_cons]; omega
    · simp only [Function.update_of_ne hk] at ip; omega

/-- A completely explicit finite-state Boolean-stack subroutine, with the
same clean input/output convention as the frozen TM2 uniformity target. -/
structure Procedure {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) where
  K : Type
  finiteK : Fintype K
  decideK : DecidableEq K
  input : K
  output : K
  program : Program K
  bound : Polynomial ℕ
  runs : ∀ a, ∃ c, c ≤ bound.eval (ea a).length ∧
    @Runs K decideK program (@singletonStore K decideK input (ea a)) (@singletonStore K decideK output (eb (f a))) c

attribute [instance] Procedure.finiteK Procedure.decideK
namespace Procedure
variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}

lemma output_length_le (p : Procedure ea eb f) (a : α) :
    (eb (f a)).length ≤ (ea a).length+p.bound.eval (ea a).length := by
  obtain ⟨c,hc,hr⟩ := p.runs a
  have h := hr.length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases he : p.output=p.input
  · simp only [he,Function.update_self] at h; omega
  · simp only [Function.update_of_ne he,List.length_nil,Nat.zero_add] at h; omega

end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackRelabel
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

variable {K L : Type}
def Program.relabel (f : K → L) : Program K → Program L
  | .skip => .skip
  | .push k b => .push (f k) b
  | .seq p q => .seq (p.relabel f) (q.relabel f)
  | .cases k p q r => .cases (f k) (p.relabel f) (q.relabel f) (r.relabel f)
  | .loop k p q => .loop (f k) (p.relabel f) (q.relabel f)

/-- An extension of a small register store with arbitrary untouched registers. -/
noncomputable def overlay (f : K ↪ L) (base : Store L) (s : Store K) : Store L := by
  classical
  exact fun j => if h : ∃ i, f i=j then s (Classical.choose h) else base j

lemma overlay_at (f : K ↪ L) (base : Store L) (s : Store K) (i : K) :
    overlay f base s (f i)=s i := by
  classical
  unfold overlay
  rw [dite_eq_left ⟨i,rfl⟩]
  congr 1
  apply f.injective
  exact Classical.choose_spec (show ∃ k, f k=f i from ⟨i,rfl⟩)

lemma overlay_outside (f : K ↪ L) (base : Store L) (s : Store K) (j : L)
    (h : ∀ i, f i≠j) : overlay f base s j=base j := by
  classical
  unfold overlay
  exact dite_eq_right (by simpa only [not_exists] using h)

variable [DecidableEq K] [DecidableEq L]

lemma overlay_update (f : K ↪ L) (base : Store L) (s : Store K) (k : K) (xs : List Bool) :
    overlay f base (Function.update s k xs)=Function.update (overlay f base s) (f k) xs := by
  funext j
  by_cases hj : ∃ i,f i=j
  · rcases hj with ⟨i,rfl⟩
    rw [overlay_at]
    by_cases h : i=k
    · subst i; simp
    · have hf : f i≠f k := fun h' => h (f.injective h')
      simp only [Function.update_of_ne h,Function.update_of_ne hf,overlay_at]
  · have h : ∀ i,f i≠j := by simpa only [not_exists] using hj
    rw [overlay_outside f base _ j h,Function.update_of_ne (Ne.symm (h k)),
      overlay_outside f base s j h]

/-- Exact-cost subroutine embedding. Scratch separation is proved, not assumed
as an extra TM operation. -/
lemma Runs.relabel {p : Program K} {s t : Store K} {c : ℕ}
    (h : Runs p s t c) (f : K ↪ L) (base : Store L) :
    Runs (p.relabel f) (overlay f base s) (overlay f base t) c := by
  induction h with
  | skip s => exact Runs.skip _
  | push s k b =>
    rw [overlay_update]
    simpa only [overlay_at, Program.relabel] using Runs.push (overlay f base s) (f k) b
  | seq hp hq ip iq => exact Runs.seq ip iq
  | @cases_nil k p q r s t a hs hr ih =>
    exact Runs.cases_nil (by rw [overlay_at,hs]) ih
  | @cases_false k p q r s t xs a hs hr ih =>
    rw [overlay_update] at ih
    exact Runs.cases_false (by rw [overlay_at,hs]) ih
  | @cases_true k p q r s t xs a hs hr ih =>
    rw [overlay_update] at ih
    exact Runs.cases_true (by rw [overlay_at,hs]) ih
  | @loop_nil k p q s hs => exact Runs.loop_nil (by rw [overlay_at,hs])
  | @loop_false k p q s t u xs a b hs hp hq ip iq =>
    rw [overlay_update] at ip
    exact Runs.loop_false (by rw [overlay_at,hs]) ip iq
  | @loop_true k p q s t u xs a b hs hp hq ip iq =>
    rw [overlay_update] at ip
    exact Runs.loop_true (by rw [overlay_at,hs]) ip iq
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackComposition
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {K L : Type} [DecidableEq K] [DecidableEq L]

omit [DecidableEq K] [DecidableEq L] in
lemma overlay_empty (f : K ↪ L) : overlay f (fun _=>[]) (fun _=>[])=fun _=>[] := by
  funext j
  by_cases h : ∃ i,f i=j
  · rcases h with ⟨i,rfl⟩; exact overlay_at f _ _ i
  · exact overlay_outside f _ _ j (by simpa only [not_exists] using h)
lemma overlay_singleton (f : K ↪ L) (k : K) (xs : List Bool) :
    overlay f (fun _=>[]) (singletonStore k xs)=singletonStore (f k) xs := by
  rw [singletonStore,overlay_update,overlay_empty]
  rfl

/-- Move an entire word without reversing its order. Each symbol is pushed
and popped twice; this is not an atomic bulk-copy instruction. -/
def moveWord (a b t : K) : Program K := .seq (reverseMove a t) (reverseMove t b)
lemma moveWord_runs (a b t : K) (hab : a≠b) (hat : a≠t) (hbt : b≠t) (xs : List Bool) :
    Runs (moveWord a b t) (singletonStore a xs) (singletonStore b xs) (4*xs.length+2) := by
  let s := singletonStore a xs
  let u := Function.update (Function.update s a []) t ((s a).reverse++s t)
  have hh := Runs.seq (reverseMove_runs a t hat s) (reverseMove_runs t b hbt.symm u)
  change Runs (.seq _ _) _ _ _
  convert hh using 1
  · funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht : k=t <;>
      simp_all [u,s,singletonStore,Function.update,Ne.symm hat,Ne.symm hab,Ne.symm hbt]
  · simp only [u,Function.update_self,s,singletonStore,Function.update_self]
    simp only [Function.update_of_ne hat.symm,List.append_nil,List.length_reverse]
    omega

namespace Procedure
variable {α β γ : Type} {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool}
  {f : α→β} {g : β→γ}

def joinLeft (A B : Type) : A ↪ A ⊕ (B ⊕ Unit) := ⟨Sum.inl,Sum.inl_injective⟩
def joinRight (A B : Type) : B ↪ A ⊕ (B ⊕ Unit) :=
  ⟨Sum.inr ∘ Sum.inl,Sum.inr_injective.comp Sum.inl_injective⟩

lemma eval_nat_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum,Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i))

/-- Checked composition for actual finite Boolean-stack procedures. This
constructs the combined program and accounts for the intermediate-word copy;
it does NOT invoke Mathlib's unproved TM2 polytime-composition declaration. -/
noncomputable def comp (q : Procedure eb ec g) (p : Procedure ea eb f) :
    Procedure ea ec (g ∘ f) where
  K := p.K ⊕ (q.K ⊕ Unit)
  finiteK := inferInstance
  decideK := inferInstance
  input := Sum.inl p.input
  output := Sum.inr (Sum.inl q.output)
  program := .seq (p.program.relabel (joinLeft p.K q.K))
    (.seq (moveWord (Sum.inl p.output) (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ())))
      (q.program.relabel (joinRight p.K q.K)))
  bound := p.bound+(Polynomial.C 4*(Polynomial.X+p.bound)+Polynomial.C 2)+
    q.bound.comp (Polynomial.X+p.bound)
  runs a := by
    obtain ⟨cp,hcp,hp⟩ := p.runs a
    obtain ⟨cq,hcq,hq⟩ := q.runs (f a)
    have hleft := hp.relabel (joinLeft p.K q.K) (fun _=>[])
    have hright := hq.relabel (joinRight p.K q.K) (fun _=>[])
    simp only [overlay_singleton] at hleft hright
    have hmove := moveWord_runs (K:=p.K ⊕ (q.K ⊕ Unit)) (Sum.inl p.output)
      (Sum.inr (Sum.inl q.input)) (Sum.inr (Sum.inr ()))
      (by simp) (by simp) (by simp) (eb (f a))
    refine ⟨cq+(4*(eb (f a)).length+2)+cp,?_,Runs.seq hleft (Runs.seq hmove hright)⟩
    have hlen := p.output_length_le a
    have hmono := eval_nat_mono q.bound hlen
    dsimp only at hmono
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp]
    omega
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackFrames
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {K L : Type}
def sumStore (s : Store K) (t : Store L) : Store (K ⊕ L) := Sum.elim s t
@[simp] lemma sumStore_left (s : Store K) (t : Store L) (k : K) :
    sumStore s t (Sum.inl k)=s k := rfl
@[simp] lemma sumStore_right (s : Store K) (t : Store L) (l : L) :
    sumStore s t (Sum.inr l)=t l := rfl
lemma sumStore_empty : sumStore (fun _ : K=>[]) (fun _ : L=>[])=fun _=>[] := by
  funext j; cases j <;> rfl

def leftEmbed (K L : Type) : K ↪ K ⊕ L := ⟨Sum.inl,Sum.inl_injective⟩
lemma overlay_left (s : Store K) (t : Store L) :
    overlay (leftEmbed K L) (sumStore (fun _=>[]) t) s=sumStore s t := by
  funext j
  cases j with
  | inl j => exact overlay_at _ _ _ j
  | inr j => exact overlay_outside _ _ _ _ (by intro i; simp [leftEmbed])

variable [DecidableEq K] [DecidableEq L]
@[simp] lemma sumStore_update_left (s : Store K) (t : Store L) (k : K) (xs : List Bool) :
    Function.update (sumStore s t) (Sum.inl k) xs=sumStore (Function.update s k xs) t := by
  funext j; cases j <;> simp [Function.update,sumStore]
@[simp] lemma sumStore_update_right (s : Store K) (t : Store L) (k : L) (xs : List Bool) :
    Function.update (sumStore s t) (Sum.inr k) xs=sumStore s (Function.update t k xs) := by
  funext j; cases j <;> simp [Function.update,sumStore]
lemma sumStore_singleton_left (k : K) (xs : List Bool) :
    singletonStore (Sum.inl k) xs=sumStore (singletonStore k xs) (fun _ : L=>[]) := by
  rw [singletonStore,←sumStore_empty,sumStore_update_left]; rfl

lemma Runs.left {p : Program K} {s u : Store K} {c : ℕ} (h : Runs p s u c) (t : Store L) :
    Runs (p.relabel Sum.inl) (sumStore s t) (sumStore u t) c := by
  have hh := h.relabel (leftEmbed K L) (sumStore (fun _=>[]) t)
  rw [overlay_left,overlay_left] at hh
  exact hh

namespace Procedure
variable {α β : Type} {ea : α→List Bool} {eb : β→List Bool} {f g : α→β}
def congrFun (p : Procedure ea eb f) (h : ∀ a,f a=g a) : Procedure ea eb g where
  K:=p.K
  finiteK:=p.finiteK
  decideK:=p.decideK
  input:=p.input
  output:=p.output
  program:=p.program
  bound:=p.bound
  runs a:=by simpa only [h a] using p.runs a

noncomputable def identity (ea : α→List Bool) : Procedure ea ea id where
  K:=Unit
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=()
  output:=()
  program:=.skip
  bound:=1
  runs a:=⟨1,by simp,Runs.skip _⟩
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackQuotation
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

/-- Prefix-free quoting for one Boolean word. Both constructor tags and payload
bits are literal stack symbols. It is used only by the classical generator. -/
def quoteBits (xs : List Bool) : List Bool :=
  xs.flatMap (fun b=>[true,b]) ++ [false]
@[simp] lemma quoteBits_nil : quoteBits []=[false] := rfl
@[simp] lemma quoteBits_cons (b : Bool) (xs : List Bool) :
    quoteBits (b::xs)=true::b::quoteBits xs := rfl
lemma quoteBits_length (xs : List Bool) : (quoteBits xs).length=2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [quoteBits_cons,List.length_cons,ih]; omega

def pairBits (xs ys : List Bool) : List Bool := quoteBits xs++ys
lemma pairBits_length (xs ys : List Bool) :
    (pairBits xs ys).length=2*xs.length+ys.length+1 := by
  simp only [pairBits,List.length_append,quoteBits_length]; omega

variable {K : Type} [DecidableEq K]
def quoteLoop (a t : K) : Program K :=
  .loop a (.seq (.push t true) (.push t false)) (.seq (.push t true) (.push t true))
def quoteMove (a b t : K) : Program K :=
  .seq (quoteLoop a t) (.seq (.push t false) (reverseMove t b))

lemma quoteLoop_runs (a t : K) (hat : a≠t) (s : Store K) :
    Runs (quoteLoop a t) s
      (Function.update (Function.update s a []) t
        (((s a).flatMap (fun b=>[true,b])).reverse++s t)) (3*(s a).length+1) := by
  generalize hs : s a=xs at *
  induction xs generalizing s with
  | nil =>
    have h : Function.update (Function.update s a []) t
        (([].flatMap (fun b=>[true,b])).reverse++s t)=s := by
      simp only [List.flatMap_nil,List.reverse_nil,List.nil_append]
      rw [←hs,Function.update_eq_self,Function.update_eq_self]
    rw [h]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let u := Function.update s a xs
    let v := Function.update u t (x::true::u t)
    have hva : v a=xs := by simp [v,u,hat]
    have hb : Runs (.seq (.push t true) (.push t x)) u v 2 := by
      have hh := Runs.seq (Runs.push u t true)
        (Runs.push (Function.update u t (true::u t)) t x)
      simpa only [Function.update_self,Function.update_idem] using hh
    have hh : Runs (quoteLoop a t) s
        (Function.update (Function.update v a []) t
          ((xs.flatMap (fun b=>[true,b])).reverse++v t)) (3*xs.length+1+2+1) := by
      cases x
      · exact Runs.loop_false (a:=2) (b:=3*xs.length+1) hs hb (ih v hva)
      · exact Runs.loop_true (a:=2) (b:=3*xs.length+1) hs hb (ih v hva)
    convert hh using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
    · funext k
      by_cases ha : k=a <;> by_cases ht : k=t <;>
        simp_all [v,u,Function.update,List.reverse_cons,List.append_assoc]

lemma quoteMove_runs (a b t : K) (hab : a≠b) (hat : a≠t) (hbt : b≠t)
    (s : Store K) (ht : s t=[]) :
    Runs (quoteMove a b t) s
      (Function.update (Function.update s a []) b (quoteBits (s a)++s b))
      (7*(s a).length+5) := by
  let u := Function.update (Function.update s a []) t
    (((s a).flatMap (fun b=>[true,b])).reverse++s t)
  let v := Function.update u t (false::u t)
  have hh := Runs.seq (quoteLoop_runs a t hat s)
    (Runs.seq (Runs.push u t false) (reverseMove_runs t b hbt.symm v))
  change Runs (.seq _ _) _ _ _
  convert hh using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
  · funext k
    by_cases ha : k=a <;> by_cases hb : k=b <;> by_cases ht' : k=t <;>
      simp_all [u,v,Function.update,quoteBits,Ne.symm hat,Ne.symm hab,Ne.symm hbt]
  · simp only [v,Function.update_self,u,Function.update_self,ht,List.append_nil,
      List.length_cons,List.length_reverse]
    have hl : ((s a).flatMap (fun b=>[true,b])).length=2*(s a).length := by
      have h:=quoteBits_length (s a)
      simp only [quoteBits,List.length_append,List.length_cons,List.length_nil] at h
      omega
    rw [hl]; omega

def unquoteBody (a t c : K) : Program K :=
  .cases a .skip .skip
    (.cases a .skip (.seq (.push t false) (.push c true))
      (.seq (.push t true) (.push c true)))
def unquoteLoop (a t c : K) : Program K :=
  .loop c (unquoteBody a t c) (unquoteBody a t c)
def unquoteMove (a b t c : K) : Program K :=
  .seq (.push c true) (.seq (unquoteLoop a t c) (reverseMove t b))

lemma unquoteLoop_runs (a t c : K) (hat : a≠t) (hac : a≠c) (htc : t≠c)
    (xs ys : List Bool) (s : Store K) (ha : s a=quoteBits xs++ys) (hc : s c=[true]) :
    Runs (unquoteLoop a t c) s
      (Function.update (Function.update (Function.update s a ys) c []) t (xs.reverse++s t))
      (5*xs.length+4) := by
  induction xs generalizing s with
  | nil =>
    let u := Function.update s c []
    let v := Function.update u a ys
    have hua : u a=false::ys := by simp [u,hac,ha]
    have hvc : v c=[] := by simp [v,u,hac.symm]
    have hb : Runs (unquoteBody a t c) u v 2 := Runs.cases_false hua (Runs.skip v)
    have hh := Runs.loop_true (p:=unquoteBody a t c) hc hb (Runs.loop_nil hvc)
    change Runs (.loop _ _ _) _ _ _
    convert hh using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
    · funext k
      by_cases ha' : k=a <;> by_cases hc' : k=c <;> by_cases ht' : k=t <;>
        simp_all [v,u,Function.update,Ne.symm hat,Ne.symm hac,Ne.symm htc]
  | cons x xs ih =>
    let u := Function.update s c []
    let v := Function.update u a (x::quoteBits xs++ys)
    let w := Function.update v a (quoteBits xs++ys)
    let z := Function.update (Function.update w t (x::w t)) c [true]
    have hua : u a=true::x::quoteBits xs++ys := by simp [u,hac,ha]
    have hva : v a=x::quoteBits xs++ys := by simp [v]
    have hzc : z c=[true] := by simp [z]
    have hza : z a=quoteBits xs++ys := by simp [z,w,v,hat,hac]
    have hb : Runs (unquoteBody a t c) u z 4 := by
      apply Runs.cases_true hua
      have hh := Runs.seq (Runs.push w t x)
        (Runs.push (Function.update w t (x::w t)) c true)
      have hc0 : Function.update w t (x::w t) c=[] := by simp [w,v,u,htc.symm,hac.symm]
      rw [hc0] at hh
      cases x
      · exact Runs.cases_false hva hh
      · exact Runs.cases_true hva hh
    have hh := Runs.loop_true hc hb (ih z hza hzc)
    change Runs (.loop _ _ _) _ _ _
    convert hh using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
    · funext k
      by_cases ha' : k=a <;> by_cases hc' : k=c <;> by_cases ht' : k=t <;>
        simp_all [z,w,v,u,Function.update,Ne.symm hat,Ne.symm hac,Ne.symm htc,
          List.reverse_cons,List.append_assoc]

lemma unquoteMove_runs (a b t c : K) (hab : a≠b) (hat : a≠t) (hac : a≠c)
    (hbt : b≠t) (hbc : b≠c) (htc : t≠c)
    (xs ys : List Bool) (s : Store K) (ha : s a=quoteBits xs++ys)
    (ht : s t=[]) (hc : s c=[]) :
    Runs (unquoteMove a b t c) s
      (Function.update (Function.update s a ys) b (xs++s b)) (7*xs.length+6) := by
  let u := Function.update s c [true]
  let v := Function.update (Function.update (Function.update u a ys) c []) t (xs.reverse++u t)
  have hua : u a=quoteBits xs++ys := by simp [u,hac,ha]
  have huc : u c=[true] := by simp [u]
  have hp : Runs (.push c true) s u 1 := by simpa only [hc] using Runs.push s c true
  have hh := Runs.seq hp (Runs.seq (unquoteLoop_runs a t c hat hac htc xs ys u hua huc)
    (reverseMove_runs t b hbt.symm v))
  change Runs (.seq _ _) _ _ _
  convert hh using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
  · funext k
    by_cases ha' : k=a <;> by_cases hb' : k=b <;> by_cases ht' : k=t <;> by_cases hc' : k=c <;>
      simp_all [v,u,Function.update,Ne.symm hab,Ne.symm hat,Ne.symm hac,Ne.symm hbt,
        Ne.symm hbc,Ne.symm htc]
  · simp only [v,Function.update_self,u,Function.update_of_ne htc,ht,List.append_nil,
      List.length_reverse]; omega
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackConstants
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {K : Type} [DecidableEq K]
/-- A fixed finite list is part of the program, not a run-time oracle. -/
def pushWord (k : K) : List Bool→Program K
  | []=>.skip
  | b::bs=>.seq (pushWord k bs) (.push k b)
lemma pushWord_runs (k : K) (xs : List Bool) (s : Store K) :
    Runs (pushWord k xs) s (Function.update s k (xs++s k)) (xs.length+1) := by
  induction xs with
  | nil=>simpa [pushWord] using Runs.skip s
  | cons b bs ih=>
    have hh:=Runs.seq ih (Runs.push (Function.update s k (bs++s k)) k b)
    simpa only [pushWord,Function.update_self,Function.update_idem,List.cons_append,
      List.length_cons,Nat.add_comm] using hh
namespace Procedure
variable {α β : Type} (ea : α→List Bool) (eb : β→List Bool)
noncomputable def constant (b : β) : Procedure ea eb (fun _=>b) where
  K:=Fin 1
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=0
  program:=.seq (clear 0) (pushWord 0 (eb b))
  bound:=Polynomial.C 2*Polynomial.X+Polynomial.C ((eb b).length+2)
  runs a:=by
    let s : Store (Fin 1):=singletonStore 0 (ea a)
    let u : Store (Fin 1):=Function.update s 0 []
    have hc:=clear_runs (0 : Fin 1) s
    have hp:=pushWord_runs (0 : Fin 1) (eb b) u
    have hh:=Runs.seq hc hp
    refine ⟨((eb b).length+1)+(2*(ea a).length+1),by simp;omega,?_⟩
    convert hh using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
    · funext k;fin_cases k;simp [u,s,singletonStore]
    · simp [s,singletonStore]

/-- Count each actual symbol, returning a unary length. -/
noncomputable def length : Procedure (id : List Bool→List Bool)
    (fun n=>List.replicate n true) List.length where
  K:=Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=1
  program:=.loop 0 (.push 1 true) (.push 1 true)
  bound:=Polynomial.C 2*Polynomial.X+1
  runs xs:=by
    have h : ∀ xs (s : Store (Fin 2)),s 0=xs→
        Runs (.loop 0 (.push 1 true) (.push 1 true)) s
          (Function.update (Function.update s 0 []) 1 (List.replicate xs.length true++s 1))
          (2*xs.length+1) := by
      intro ys; induction ys with
      | nil=>
        intro s hs
        have he : Function.update (Function.update s 0 []) 1
            (List.replicate ([] : List Bool).length true++s 1)=s := by
          simp only [List.length_nil,List.replicate_zero,List.nil_append]
          rw [←hs,Function.update_eq_self,Function.update_eq_self]
        rw [he];exact Runs.loop_nil hs
      | cons y ys ih=>
        intro s hs
        let u:=Function.update s 0 ys
        let v:=Function.update u 1 (true::u 1)
        have hv : v 0=ys:=by simp [v,u]
        have htail:=ih v hv
        have hh : Runs (.loop 0 (.push 1 true) (.push 1 true)) s
            (Function.update (Function.update v 0 []) 1 (List.replicate ys.length true++v 1))
            (2*ys.length+1+1+1) := by
          cases y
          · exact Runs.loop_false (a:=1) (b:=2*ys.length+1) hs (Runs.push u 1 true) htail
          · exact Runs.loop_true (a:=1) (b:=2*ys.length+1) hs (Runs.push u 1 true) htail
        convert hh using 1 <;> try { simp only [List.length_cons, List.length_nil] <;> omega }
        · funext k;fin_cases k <;> simp [u,v,Function.update,List.replicate_succ]
          rw [←List.cons_append,←List.replicate_succ,List.replicate_succ',List.append_assoc]
          rfl
    refine ⟨2*xs.length+1,by simp,?_⟩
    convert h xs (singletonStore 0 xs) (by simp [singletonStore]) using 1 <;>
      (funext k;fin_cases k <;> simp [singletonStore,Function.update])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackProducts
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

def prodCode {α β : Type} (ea : α→List Bool) (eb : β→List Bool) (x : α×β) : List Bool :=
  pairBits (ea x.1) (eb x.2)

namespace Procedure
variable {α β γ : Type} {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool} {f : α→β}

/-- Run a procedure on the first component, keeping the second component
literally on a disjoint stack. Parsing and re-quoting are explicitly charged. -/
noncomputable def left (p : Procedure ea eb f) (ec : γ→List Bool) :
    Procedure (prodCode ea ec) (prodCode eb ec) (fun x=>(f x.1,x.2)) where
  K:=p.K ⊕ Fin 3
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.seq (unquoteMove (Sum.inr 0) (Sum.inl p.input) (Sum.inr 1) (Sum.inr 2))
    (.seq (p.program.relabel Sum.inl)
      (quoteMove (Sum.inl p.output) (Sum.inr 0) (Sum.inr 1)))
  bound:=Polynomial.C 14*Polynomial.X+Polynomial.C 8*p.bound+Polynomial.C 11
  runs x:=by
    obtain ⟨cp,hcp,hp⟩:=p.runs x.1
    let s : Store (p.K ⊕ Fin 3):=singletonStore (Sum.inr 0) (prodCode ea ec x)
    let u : Store (p.K ⊕ Fin 3):=sumStore (singletonStore p.input (ea x.1))
      (singletonStore 0 (ec x.2))
    let v : Store (p.K ⊕ Fin 3):=sumStore (singletonStore p.output (eb (f x.1)))
      (singletonStore 0 (ec x.2))
    have hparse : Runs (unquoteMove (Sum.inr 0) (Sum.inl p.input) (Sum.inr 1) (Sum.inr 2))
        s u (7*(ea x.1).length+6) := by
      have hh:=unquoteMove_runs (Sum.inr 0 : p.K ⊕ Fin 3) (Sum.inl p.input)
        (Sum.inr 1) (Sum.inr 2) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (ea x.1) (ec x.2) s (by simp [s,singletonStore,prodCode,pairBits])
        (by simp [s,singletonStore]) (by simp [s,singletonStore])
      convert hh using 1
      funext k
      cases k with
      | inl k => by_cases hk : k=p.input <;> simp_all [s,u,singletonStore,sumStore,Function.update]
      | inr k => fin_cases k <;> simp [s,u,singletonStore,sumStore,Function.update]
    have hcall : Runs (p.program.relabel Sum.inl) u v cp := hp.left (singletonStore (0 : Fin 3) (ec x.2))
    have hquote : Runs (quoteMove (Sum.inl p.output) (Sum.inr 0) (Sum.inr 1)) v
        (singletonStore (Sum.inr 0) (pairBits (eb (f x.1)) (ec x.2)))
        (7*(eb (f x.1)).length+5) := by
      have hh:=quoteMove_runs (Sum.inl p.output : p.K ⊕ Fin 3)
        (Sum.inr 0) (Sum.inr 1) (by simp) (by simp) (by simp) v (by simp [v,singletonStore])
      convert hh using 1
      · funext k
        cases k with
        | inl k => by_cases hk : k=p.output <;>
            simp_all [v,singletonStore,sumStore,Function.update]
        | inr k => fin_cases k <;> simp [v,singletonStore,sumStore,Function.update,pairBits]
      · simp [v,singletonStore]
    refine ⟨(7*(eb (f x.1)).length+5)+cp+(7*(ea x.1).length+6),?_,
      Runs.seq hparse (Runs.seq hcall hquote)⟩
    have hlen:=p.output_length_le x.1
    have hx : (ea x.1).length≤(prodCode ea ec x).length := by
      simp only [prodCode,pairBits_length]; omega
    have hm:=eval_nat_mono p.bound hx
    dsimp only at hm
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

/-- Exchange two quoted word fields, without a unit-cost tuple operation. -/
noncomputable def swap (ea : α→List Bool) (eb : β→List Bool) :
    Procedure (prodCode ea eb) (prodCode eb ea) Prod.swap where
  K:=Fin 4
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=1
  program:=.seq (unquoteMove 0 1 2 3) (quoteMove 0 1 2)
  bound:=Polynomial.C 7*Polynomial.X+Polynomial.C 11
  runs x:=by
    let s : Store (Fin 4):=singletonStore 0 (prodCode ea eb x)
    let u : Store (Fin 4):=Function.update (singletonStore 0 (eb x.2)) 1 (ea x.1)
    have h1 : Runs (unquoteMove 0 1 2 3) s u (7*(ea x.1).length+6) := by
      have hh:=unquoteMove_runs (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (ea x.1) (eb x.2) s
        (by simp [s,singletonStore,prodCode,pairBits])
        (by simp [s,singletonStore]) (by simp [s,singletonStore])
      convert hh using 1
      funext k; fin_cases k <;> simp [s,u,singletonStore,Function.update]
    have h2 : Runs (quoteMove 0 1 2) u (singletonStore 1 (prodCode eb ea x.swap))
        (7*(eb x.2).length+5) := by
      have hh:=quoteMove_runs (0 : Fin 4) 1 2 (by decide) (by decide) (by decide) u
        (by simp [u,singletonStore])
      convert hh using 1
      · funext k; fin_cases k <;> simp [u,singletonStore,Function.update,prodCode,pairBits]
      · simp [u,singletonStore]
    refine ⟨(7*(eb x.2).length+5)+(7*(ea x.1).length+6),?_,Runs.seq h1 h2⟩
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      prodCode,pairBits_length]
    omega

/-- Two arbitrary already verified subroutines acting independently on a pair. -/
noncomputable def parallel {δ : Type} {ed : δ→List Bool} {g : γ→δ}
    (p : Procedure ea eb f) (q : Procedure ec ed g) :
    Procedure (prodCode ea ec) (prodCode eb ed) (fun x=>(f x.1,g x.2)) :=
  (((swap ed eb).comp ((q.left eb).comp ((swap eb ec).comp (p.left ec)))).congrFun
    (by intro x; rfl))
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackChoice
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

def leftPublic (K L : Type) : (K ⊕ Fin 2) ↪ ((K ⊕ L) ⊕ Fin 2) where
  toFun := fun k=>match k with | .inl i=>.inl (.inl i) | .inr i=>.inr i
  inj' := by intro i j h; cases i <;> cases j <;> simp_all

def rightPublic (K L : Type) : (L ⊕ Fin 2) ↪ ((K ⊕ L) ⊕ Fin 2) where
  toFun := fun k=>match k with | .inl i=>.inl (.inr i) | .inr i=>.inr i
  inj' := by intro i j h; cases i <;> cases j <;> simp_all

namespace Procedure
variable {α β γ : Type} {ea : α→List Bool} {eb : β→List Bool} {f g : α→β}
/-- A same-wire interface, even when the input and output word encodings differ. -/
noncomputable abbrev shared (p : Procedure ea eb f) : Procedure ea eb f where
  K:=p.K ⊕ Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.seq (moveWord (Sum.inr 0) (Sum.inl p.input) (Sum.inr 1))
    (.seq (p.program.relabel Sum.inl)
      (moveWord (Sum.inl p.output) (Sum.inr 0) (Sum.inr 1)))
  bound:=Polynomial.C 8*Polynomial.X+Polynomial.C 5*p.bound+Polynomial.C 4
  runs a:=by
    obtain ⟨cp,hcp,hp⟩:=p.runs a
    have h1:=moveWord_runs (Sum.inr 0 : p.K ⊕ Fin 2) (Sum.inl p.input) (Sum.inr 1)
      (by simp) (by simp) (by simp) (ea a)
    have h2:=hp.relabel (leftEmbed p.K (Fin 2)) (fun _=>[])
    simp only [overlay_singleton] at h2
    have h3:=moveWord_runs (Sum.inl p.output : p.K ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1)
      (by simp) (by simp) (by simp) (eb (f a))
    refine ⟨(4*(eb (f a)).length+2)+cp+(4*(ea a).length+2),?_,
      Runs.seq h1 (Runs.seq h2 h3)⟩
    have hl:=p.output_length_le a
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

/-- Reinterpret the domain, with its entire previous encoding still on tape. -/
def precompose (p : Procedure ea eb f) (h : γ→α) :
    Procedure (fun a=>ea (h a)) eb (fun a=>f (h a)) where
  K:=p.K
  finiteK:=p.finiteK
  decideK:=p.decideK
  input:=p.input
  output:=p.output
  program:=p.program
  bound:=p.bound
  runs a:=p.runs (h a)

def congrEncoding (p : Procedure ea eb f) {ec : α→List Bool} {ed : β→List Bool}
    (ha : ∀a,ea a=ec a) (hb : ∀b,eb b=ed b) : Procedure ec ed f where
  K:=p.K
  finiteK:=p.finiteK
  decideK:=p.decideK
  input:=p.input
  output:=p.output
  program:=p.program
  bound:=p.bound
  runs a:=by simpa only [ha,hb] using p.runs a

/-- Change the mathematical output only when its *actual encoded word* agrees. -/
def result (p : Procedure ea eb f) {ec : γ→List Bool} {h : α→γ}
    (hr : ∀a,eb (f a)=ec (h a)) : Procedure ea ec h where
  K:=p.K
  finiteK:=p.finiteK
  decideK:=p.decideK
  input:=p.input
  output:=p.output
  program:=p.program
  bound:=p.bound
  runs a:=by simpa only [hr a] using p.runs a

noncomputable def unprefix (ea : α→List Bool) (b : Bool) :
    Procedure (fun a=>b::ea a) ea id where
  K:=Unit
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=()
  output:=()
  program:=.cases () .skip .skip .skip
  bound:=Polynomial.C 2
  runs a:=by
    refine ⟨2,by simp,?_⟩
    have hu : Function.update (singletonStore () (b::ea a)) () (ea a)=
        singletonStore () (ea a):=by simp [singletonStore]
    cases b
    · exact hu ▸ Runs.cases_false (by simp [singletonStore]) (Runs.skip _)
    · exact hu ▸ Runs.cases_true (by simp [singletonStore]) (Runs.skip _)

noncomputable def chooseBit (p : Procedure ea eb f) (q : Procedure ea eb g) :
    Procedure (fun x : Bool×α=>x.1::ea x.2) eb (fun x=>if x.1 then g x.2 else f x.2) where
  K:=(p.K ⊕ q.K) ⊕ Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.cases (Sum.inr 0) .skip
    (p.shared.program.relabel (leftPublic p.K q.K))
    (q.shared.program.relabel (rightPublic p.K q.K))
  bound:=p.shared.bound+q.shared.bound+1
  runs x:=by
    rcases x with ⟨b,a⟩
    have hpmono:=eval_nat_mono p.shared.bound (Nat.le_succ (ea a).length)
    have hqmono:=eval_nat_mono q.shared.bound (Nat.le_succ (ea a).length)
    cases b
    · obtain ⟨c,hc,hd⟩:=p.shared.runs a
      have hh:=hd.relabel (leftPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : leftPublic p.K q.K p.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hpmono).trans (Nat.le_add_right _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (false::ea a)) (Sum.inr 0) (ea a)=singletonStore (Sum.inr 0) (ea a):=by
          simp [singletonStore]
        simpa only [hu] using Runs.cases_false (p:=Program.skip)
          (r:=q.shared.program.relabel (rightPublic p.K q.K))
          (xs:=ea a) (s:=singletonStore (Sum.inr 0) (false::ea a)) (by simp [singletonStore])
          (by rw [hu];exact hh)
    · obtain ⟨c,hc,hd⟩:=q.shared.runs a
      have hh:=hd.relabel (rightPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : rightPublic p.K q.K q.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hqmono).trans (Nat.le_add_left _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (true::ea a)) (Sum.inr 0) (ea a)=singletonStore (Sum.inr 0) (ea a):=by
          simp [singletonStore]
        simpa only [hu] using Runs.cases_true (p:=Program.skip)
          (q:=p.shared.program.relabel (leftPublic p.K q.K))
          (xs:=ea a) (s:=singletonStore (Sum.inr 0) (true::ea a)) (by simp [singletonStore])
          (by rw [hu];exact hh)

abbrev boolCode (b : Bool) : List Bool := [b]
noncomputable def choose (p : Procedure ea eb f) (q : Procedure ea eb g) :
    Procedure (prodCode boolCode ea) eb (fun x=>if x.1 then g x.2 else f x.2) := by
  let pp:=p.comp (unprefix ea false)
  let qq:=q.comp (unprefix ea false)
  exact ((chooseBit pp qq).comp
    (unprefix (fun x : Bool×α=>x.1::false::ea x.2) true)).congrEncoding
      (by intro x;rfl) (by intro b;rfl)
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackWords
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
namespace Procedure
variable {α : Type}
noncomputable def prepend (ea : α→List Bool) (xs : List Bool) :
    Procedure ea (fun a=>xs++ea a) id where
  K:=Unit
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=()
  output:=()
  program:=pushWord () xs
  bound:=Polynomial.C (xs.length+1)
  runs a:=by
    refine ⟨xs.length+1,by simp,?_⟩
    simpa [singletonStore] using pushWord_runs () xs (singletonStore () (ea a))

noncomputable def reverse : Procedure (id : List Bool→List Bool) id List.reverse where
  K:=Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=1
  program:=reverseMove 0 1
  bound:=Polynomial.C 2*Polynomial.X+1
  runs xs:=by
    have hh:=reverseMove_runs (0 : Fin 2) 1 (by decide) (singletonStore 0 xs)
    refine ⟨2*xs.length+1,by simp,?_⟩
    convert hh using 1
    · funext k;fin_cases k <;> simp [singletonStore,Function.update]
    · simp [singletonStore]
    · simp [singletonStore]

noncomputable def tail : Procedure (id : List Bool→List Bool) id List.tail where
  K:=Unit
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=()
  output:=()
  program:=.cases () .skip .skip .skip
  bound:=Polynomial.C 2
  runs xs:=by
    refine ⟨2,by simp,?_⟩
    cases xs with
    | nil=>exact Runs.cases_nil (by simp [singletonStore]) (Runs.skip _)
    | cons b bs=>
      have hu : Function.update (singletonStore () (b::bs)) () bs=singletonStore () bs:=by
        simp [singletonStore]
      cases b
      · exact hu ▸ Runs.cases_false (by simp [singletonStore]) (Runs.skip _)
      · exact hu ▸ Runs.cases_true (by simp [singletonStore]) (Runs.skip _)

noncomputable def isEmpty : Procedure (id : List Bool→List Bool) boolCode List.isEmpty where
  K:=Unit
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=()
  output:=()
  program:=.cases () (.push () true)
    (.seq (clear ()) (.push () false)) (.seq (clear ()) (.push () false))
  bound:=Polynomial.C 2*Polynomial.X+Polynomial.C 3
  runs xs:=by
    cases xs with
    | nil=>
      refine ⟨2,by simp,?_⟩
      exact Runs.cases_nil (by simp [singletonStore]) (by
        simpa [singletonStore,boolCode] using Runs.push (singletonStore () []) () true)
    | cons b bs=>
      let s:=singletonStore () bs
      let u:=Function.update s () []
      have hc:=clear_runs () s
      have hp:=Runs.push u () false
      have hh:=Runs.seq hc hp
      have hu : Function.update (singletonStore () (b::bs)) () bs=s:=by simp [s,singletonStore]
      have hv : Function.update u () (false::u ())=singletonStore () [false]:=by
        funext k;cases k;simp [u,s,singletonStore]
      rw [hv] at hh
      have ht : 1+(2*(s ()).length+1)=2*bs.length+2:=by simp [s,singletonStore];omega
      rw [ht] at hh
      refine ⟨2*bs.length+3,by simp,?_⟩
      cases b
      · exact Runs.cases_false (xs:=bs) (by simp [singletonStore]) (by simpa only [id_eq,hu,boolCode,List.isEmpty_cons,List.headD_cons] using hh)
      · exact Runs.cases_true (xs:=bs) (by simp [singletonStore]) (by simpa only [id_eq,hu,boolCode,List.isEmpty_cons,List.headD_cons] using hh)

noncomputable def head : Procedure (id : List Bool→List Bool) boolCode (fun xs=>xs.headD false) where
  K:=Unit
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=()
  output:=()
  program:=.cases () (.push () false)
    (.seq (clear ()) (.push () false)) (.seq (clear ()) (.push () true))
  bound:=Polynomial.C 2*Polynomial.X+Polynomial.C 3
  runs xs:=by
    cases xs with
    | nil=>
      refine ⟨2,by simp,?_⟩
      exact Runs.cases_nil (by simp [singletonStore]) (by
        simpa [singletonStore,boolCode] using Runs.push (singletonStore () []) () false)
    | cons b bs=>
      let s:=singletonStore () bs
      let u:=Function.update s () []
      have hc:=clear_runs () s
      have hp:=Runs.push u () b
      have hh:=Runs.seq hc hp
      have hu : Function.update (singletonStore () (b::bs)) () bs=s:=by simp [s,singletonStore]
      have hv : Function.update u () (b::u ())=singletonStore () [b]:=by
        funext k;cases k;simp [u,s,singletonStore]
      rw [hv] at hh
      have ht : 1+(2*(s ()).length+1)=2*bs.length+2:=by simp [s,singletonStore];omega
      rw [ht] at hh
      refine ⟨2*bs.length+3,by simp,?_⟩
      cases b
      · exact Runs.cases_false (xs:=bs) (by simp [singletonStore]) (by simpa only [id_eq,hu,boolCode,List.isEmpty_cons,List.headD_cons] using hh)
      · exact Runs.cases_true (xs:=bs) (by simp [singletonStore]) (by simpa only [id_eq,hu,boolCode,List.isEmpty_cons,List.headD_cons] using hh)

noncomputable def append : Procedure (prodCode (id : List Bool→List Bool) id) id
    (fun x=>x.1++x.2) where
  K:=Fin 4
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=0
  program:=.seq (unquoteMove 0 1 2 3) (.seq (reverseMove 1 2) (reverseMove 2 0))
  bound:=Polynomial.C 11*Polynomial.X+Polynomial.C 8
  runs x:=by
    let s : Store (Fin 4):=singletonStore 0 (prodCode id id x)
    let u : Store (Fin 4):=Function.update (singletonStore 0 x.2) 1 x.1
    let v : Store (Fin 4):=Function.update (singletonStore 0 x.2) 2 x.1.reverse
    have h1 : Runs (unquoteMove 0 1 2 3) s u (7*x.1.length+6):=by
      have hh:=unquoteMove_runs (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) x.1 x.2 s
        (by simp [s,singletonStore,prodCode,pairBits])
        (by simp [s,singletonStore]) (by simp [s,singletonStore])
      convert hh using 1
      funext k;fin_cases k <;> simp [s,u,singletonStore,Function.update]
    have h2 : Runs (reverseMove 1 2) u v (2*x.1.length+1):=by
      have hh:=reverseMove_runs (1 : Fin 4) 2 (by decide) u
      convert hh using 1
      · funext k;fin_cases k <;> simp [u,v,singletonStore,Function.update]
      · simp [u]
    have h3 : Runs (reverseMove 2 0) v (singletonStore 0 (x.1++x.2)) (2*x.1.length+1):=by
      have hh:=reverseMove_runs (2 : Fin 4) 0 (by decide) v
      convert hh using 1
      · funext k;fin_cases k <;> simp [v,singletonStore,Function.update]
      · simp [v]
    refine ⟨(2*x.1.length+1)+(2*x.1.length+1)+(7*x.1.length+6),?_,
      Runs.seq h1 (Runs.seq h2 h3)⟩
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      prodCode,pairBits_length,id_eq]
    omega
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackBasicProcedures
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
namespace Procedure
variable {α β γ : Type} {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool}
  {f : α→β} {g : α→γ}

/-- Duplicate the input word and quote the first copy to represent a pair. -/
noncomputable def duplicate (ea : α→List Bool) :
    Procedure ea (prodCode ea ea) (fun a=>(a,a)) where
  K:=Fin 4
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=3
  program:=.seq (duplicateReverse 0 1 2) (.seq (reverseMove 1 3) (quoteMove 0 3 1))
  bound:=Polynomial.C 14*Polynomial.X+Polynomial.C 8
  runs a:=by
    let s : Store (Fin 4):=singletonStore 0 (ea a)
    let u : Store (Fin 4):=Function.update s 1 (ea a).reverse
    let v : Store (Fin 4):=Function.update s 3 (ea a)
    have h1 : Runs (duplicateReverse 0 1 2) s u (5*(ea a).length+2) := by
      have hh:=duplicateReverse_runs (0 : Fin 4) 1 2 (by decide) (by decide) (by decide)
        s (by simp [s,singletonStore])
      simpa only [u,s,singletonStore,Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 4)≠0),List.append_nil] using hh
    have h2 : Runs (reverseMove 1 3) u v (2*(ea a).length+1) := by
      have hh:=reverseMove_runs (1 : Fin 4) 3 (by decide) u
      convert hh using 1
      · funext k; fin_cases k <;> simp [u,v,s,singletonStore,Function.update]
      · simp [u]
    have h3 : Runs (quoteMove 0 3 1) v
        (singletonStore 3 (prodCode ea ea (a,a))) (7*(ea a).length+5) := by
      have hh:=quoteMove_runs (0 : Fin 4) 3 1 (by decide) (by decide) (by decide) v
        (by simp [v,s,singletonStore])
      convert hh using 1
      · funext k; fin_cases k <;> simp [v,s,singletonStore,Function.update,prodCode,pairBits]
      · simp [v,s,singletonStore]
    refine ⟨(7*(ea a).length+5)+(2*(ea a).length+1)+(5*(ea a).length+2),?_,
      Runs.seq h1 (Runs.seq h2 h3)⟩
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

noncomputable def pair (p : Procedure ea eb f) (q : Procedure ea ec g) :
    Procedure ea (prodCode eb ec) (fun a=>(f a,g a)) :=
  (p.parallel q).comp (duplicate ea)

/-- Projection parses the actual prefix code and explicitly clears its tail. -/
noncomputable def first (ea : α→List Bool) (eb : β→List Bool) :
    Procedure (prodCode ea eb) ea Prod.fst where
  K:=Fin 4
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=1
  program:=.seq (unquoteMove 0 1 2 3) (clear 0)
  bound:=Polynomial.C 7*Polynomial.X+Polynomial.C 7
  runs x:=by
    let s : Store (Fin 4):=singletonStore 0 (prodCode ea eb x)
    let u : Store (Fin 4):=Function.update (singletonStore 0 (eb x.2)) 1 (ea x.1)
    have h1 : Runs (unquoteMove 0 1 2 3) s u (7*(ea x.1).length+6) := by
      have hh:=unquoteMove_runs (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (ea x.1) (eb x.2) s
        (by simp [s,singletonStore,prodCode,pairBits])
        (by simp [s,singletonStore]) (by simp [s,singletonStore])
      convert hh using 1
      funext k; fin_cases k <;> simp [s,u,singletonStore,Function.update]
    have h2 : Runs (clear 0) u (singletonStore 1 (ea x.1)) (2*(eb x.2).length+1) := by
      have hh:=clear_runs (0 : Fin 4) u
      convert hh using 1
      · funext k; fin_cases k <;> simp [u,singletonStore,Function.update]
      · simp [u,singletonStore]
    refine ⟨(2*(eb x.2).length+1)+(7*(ea x.1).length+6),?_,Runs.seq h1 h2⟩
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      prodCode,pairBits_length]
    omega

noncomputable def second (ea : α→List Bool) (eb : β→List Bool) :
    Procedure (prodCode ea eb) eb Prod.snd :=
  ((first eb ea).comp (swap ea eb)).congrFun (by intro x; rfl)

end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackBooleans
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram.Procedure
variable {β : Type}

/-- A truth table on one Boolean has two literal finite output words. This
performs no run-time computation in its Boolean branch labels. -/
noncomputable def ofBool (eb : β→List Bool) (f : Bool→β) :
    Procedure boolCode eb f := by
  let p:=constant (fun _ : Unit=>[]) eb (f false)
  let q:=constant (fun _ : Unit=>[]) eb (f true)
  exact ((chooseBit p q).precompose (fun b=>(b,()))).congrFun
    (by intro b;cases b <;> rfl)

noncomputable def ofBool₂ (eb : β→List Bool) (f : Bool→Bool→β) :
    Procedure (prodCode boolCode boolCode) eb (fun x=>f x.1 x.2) :=
  (choose (ofBool eb (f false)) (ofBool eb (f true))).congrFun
    (by rintro ⟨b,c⟩;cases b <;> rfl)

noncomputable def ofBool₃ (eb : β→List Bool) (f : Bool→Bool→Bool→β) :
    Procedure (prodCode boolCode (prodCode boolCode boolCode)) eb
      (fun x=>f x.1 x.2.1 x.2.2) :=
  (choose (ofBool₂ eb (f false)) (ofBool₂ eb (f true))).congrFun
    (by rintro ⟨b,c,d⟩;cases b <;> rfl)

noncomputable def boolNot : Procedure boolCode boolCode not := ofBool boolCode not
noncomputable def boolAnd : Procedure (prodCode boolCode boolCode) boolCode
    (fun x=>x.1 && x.2) := ofBool₂ boolCode and

noncomputable def cons : Procedure (prodCode boolCode (id : List Bool→List Bool)) id
    (fun x=>x.1::x.2) := by
  let pp : Procedure (id : List Bool→List Bool) id (fun xs=>false::xs):=
    (prepend id [false]).result (by intro xs;rfl)
  let qq : Procedure (id : List Bool→List Bool) id (fun xs=>true::xs):=
    (prepend id [true]).result (by intro xs;rfl)
  exact (choose pp qq).congrFun (by rintro ⟨b,xs⟩;cases b <;> rfl)
end ExactQuantumFactoring.BitStackProgram.Procedure

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackIncrement
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

/-- Little-endian evaluation; leading zeroes at the high end are allowed. -/
def binaryValue : List Bool → ℕ
  | [] => 0
  | b::xs => b.toNat+2*binaryValue xs

def incrementWord : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => false::incrementWord xs

def carryTail : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => carryTail xs

def carryCount : List Bool → ℕ
  | [] => 0
  | false::_ => 0
  | true::xs => carryCount xs+1

lemma carryCount_le_length (xs : List Bool) : carryCount xs≤xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [carryCount,List.length_cons]; omega
lemma incrementWord_eq (xs : List Bool) :
    incrementWord xs=List.replicate (carryCount xs) false++carryTail xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [incrementWord,carryCount,carryTail,ih,List.replicate_succ]
lemma incrementWord_length (xs : List Bool) : (incrementWord xs).length≤xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [incrementWord,List.length_cons]; omega

variable {K : Type} [DecidableEq K]
def rippleBody (a t c : K) : Program K :=
  .cases a (.push a true) (.push a true) (.seq (.push t false) (.push c true))
def ripple (a t c : K) : Program K := .loop c (rippleBody a t c) (rippleBody a t c)
def increment (a t c : K) : Program K :=
  .seq (.push c true) (.seq (ripple a t c) (reverseMove t a))

lemma ripple_runs (a t c : K) (hat : a≠t) (hac : a≠c) (htc : t≠c)
    (s : Store K) (hc : s c=[true]) :
    Runs (ripple a t c) s
      (Function.update (Function.update (Function.update s c []) a (carryTail (s a)))
        t (List.replicate (carryCount (s a)) false++s t))
      (4*(carryCount (s a)+1)) := by
  generalize hs : s a=xs at *
  induction xs generalizing s with
  | nil =>
    let u := Function.update s c []
    let v := Function.update u a [true]
    have hua : u a=[] := by simp [u,hac,hs]
    have hvc : v c=[] := by simp [v,u,hac.symm]
    have body : Runs (rippleBody a t c) u v 2 :=
      Runs.cases_nil hua (by simpa only [hua] using Runs.push u a true)
    have hh := Runs.loop_true (p:=rippleBody a t c) (a:=2) (b:=1) hc body (Runs.loop_nil hvc)
    change Runs (.loop _ _ _) _ _ _
    convert hh using 1
    · simp only [carryCount,carryTail,List.replicate_zero,List.nil_append]
      change Function.update v t (s t)=v
      rw [← show v t=s t by simp [v,u,hat.symm,htc],Function.update_eq_self]
    · rfl
  | cons x xs ih =>
    cases x
    · let u := Function.update s c []
      let w := Function.update u a xs
      let v := Function.update w a (true::xs)
      have hua : u a=false::xs := by simp [u,hac,hs]
      have hvc : v c=[] := by simp [v,w,u,hac.symm]
      have body : Runs (rippleBody a t c) u v 2 :=
        Runs.cases_false hua (by simpa only [w,Function.update_self] using Runs.push w a true)
      have hh := Runs.loop_true (p:=rippleBody a t c) (a:=2) (b:=1) hc body (Runs.loop_nil hvc)
      change Runs (.loop _ _ _) _ _ _
      convert hh using 1
      · funext k
        by_cases ha : k=a <;> by_cases ht : k=t <;> by_cases hcc : k=c <;>
          simp_all [v,w,u,Function.update,carryCount,carryTail]
      · rfl
    · let u := Function.update s c []
      let w := Function.update u a xs
      let z := Function.update w t (false::w t)
      let v := Function.update z c (true::z c)
      have hua : u a=true::xs := by simp [u,hac,hs]
      have hva : v a=xs := by simp [v,z,w,hac,hat]
      have hvc : v c=[true] := by simp [v,z,w,u,htc.symm,hac.symm]
      have body : Runs (rippleBody a t c) u v 3 :=
        Runs.cases_true (a:=2) hua (Runs.seq (Runs.push w t false) (Runs.push z c true))
      have hh := Runs.loop_true (p:=rippleBody a t c) (a:=3) (b:=4*(carryCount xs+1)) hc body (ih v hvc hva)
      change Runs (.loop _ _ _) _ _ _
      convert hh using 1
      · funext k
        by_cases ha : k=a <;> by_cases ht : k=t <;> by_cases hcc : k=c <;>
          simp_all [v,z,w,u,Function.update,carryCount,carryTail,List.replicate_succ]
        rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ',List.append_assoc]
        rfl
      · simp only [carryCount]; omega

lemma increment_runs (a t c : K) (hat : a≠t) (hac : a≠c) (htc : t≠c)
    (s : Store K) (ht : s t=[]) (hc : s c=[]) :
    Runs (increment a t c) s (Function.update s a (incrementWord (s a)))
      (6*carryCount (s a)+6) := by
  let u := Function.update s c [true]
  have hua : u a=s a := by simp [u,hac]
  have hut : u t=[] := by simp [u,ht,htc]
  have huc : u c=[true] := by simp [u]
  let v := Function.update (Function.update (Function.update u c []) a (carryTail (u a)))
    t (List.replicate (carryCount (u a)) false++u t)
  have hp : Runs (.push c true) s u 1 := by simpa only [hc] using Runs.push s c true
  have hh := Runs.seq hp
    (Runs.seq (ripple_runs a t c hat hac htc u huc) (reverseMove_runs t a hat.symm v))
  change Runs (.seq _ _) _ _ _
  convert hh using 1
  · funext k
    by_cases ha : k=a <;> by_cases htk : k=t <;> by_cases hck : k=c <;>
      simp_all [v,u,Function.update,incrementWord_eq]
  · simp only [v,Function.update_self,hut,List.append_nil,List.length_replicate,hua]
    omega

end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackIteration
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
namespace Procedure
variable {α : Type} {ea : α→List Bool} {f : α→α}

/-- Return the result to one fixed public register. Both word movements are
implemented by two reversals; no output-to-input renaming is a TM operation. -/
noncomputable def inplace (p : Procedure ea ea f) : Procedure ea ea f where
  K:=p.K ⊕ Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.seq (moveWord (Sum.inr 0) (Sum.inl p.input) (Sum.inr 1))
    (.seq (p.program.relabel Sum.inl)
      (moveWord (Sum.inl p.output) (Sum.inr 0) (Sum.inr 1)))
  bound:=Polynomial.C 8*Polynomial.X+Polynomial.C 5*p.bound+Polynomial.C 4
  runs a:=by
    obtain ⟨cp,hcp,hp⟩:=p.runs a
    have h1:=moveWord_runs (Sum.inr 0 : p.K ⊕ Fin 2) (Sum.inl p.input) (Sum.inr 1)
      (by simp) (by simp) (by simp) (ea a)
    have h2:=hp.relabel (leftEmbed p.K (Fin 2)) (fun _=>[])
    simp only [overlay_singleton] at h2
    have h3:=moveWord_runs (Sum.inl p.output : p.K ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1)
      (by simp) (by simp) (by simp) (ea (f a))
    refine ⟨(4*(ea (f a)).length+2)+cp+(4*(ea a).length+2),?_,
      Runs.seq h1 (Runs.seq h2 h3)⟩
    have hl:=p.output_length_le a
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

/-- Literal repetition of an in-place subroutine by a unary counter. Each
iteration consumes one control token; the bound charges every subroutine step. -/
lemma iterate_loop_runs {L : Type} [DecidableEq L] (p : Procedure ea ea f)
    (he : p.output=p.input) (k : L) (n : ℕ) (a : α) (B : ℕ)
    (hm : ∀ i≤n,(ea ((f^[i]) a)).length≤B) (s : Store L)
    (hs : s k=List.replicate n true) :
    ∃ c,c≤n*(p.bound.eval B+1)+1 ∧
      Runs (.loop (Sum.inr k) (p.program.relabel Sum.inl) (p.program.relabel Sum.inl))
        (sumStore (singletonStore p.input (ea a)) s)
        (sumStore (singletonStore p.input (ea ((f^[n]) a))) (Function.update s k [])) c := by
  induction n generalizing a s with
  | zero =>
    have hk : Function.update s k []=s := by
      simp only [List.replicate_zero] at hs
      rw [←hs,Function.update_eq_self]
    refine ⟨1,by simp,?_⟩
    rw [Function.iterate_zero_apply,hk]
    apply Runs.loop_nil
    exact hs
  | succ n ih =>
    let t:=Function.update s k (List.replicate n true)
    have ht : t k=List.replicate n true:=by simp [t]
    have hm' : ∀ i≤n,(ea ((f^[i]) (f a))).length≤B := by
      intro i hi
      simpa only [Function.iterate_succ_apply] using hm (i+1) (by omega)
    obtain ⟨ct,hct,hrt⟩:=ih (f a) hm' t ht
    obtain ⟨cp,hcp,hrp⟩:=p.runs a
    rw [he] at hrp
    have hcall:=hrp.left t
    have hcpB : cp≤p.bound.eval B:=
      hcp.trans (eval_nat_mono p.bound (by simpa using hm 0 (by omega)))
    have hhead : sumStore (singletonStore p.input (ea a)) s (Sum.inr k)=
        true::List.replicate n true := by simpa only [sumStore_right,List.replicate_succ] using hs
    have hbody : Runs (p.program.relabel Sum.inl)
        (Function.update (sumStore (singletonStore p.input (ea a)) s)
          (Sum.inr k) (List.replicate n true))
        (sumStore (singletonStore p.input (ea (f a))) t) cp := by
      simpa only [sumStore_update_right] using hcall
    have hh:=Runs.loop_true hhead hbody hrt
    refine ⟨ct+cp+1,?_,?_⟩
    · nlinarith
    · simpa only [t,Function.update_idem,Function.iterate_succ_apply] using hh

/-- Input-length-bounded iteration. The extra hypothesis is solely a size
invariant along the already implemented iteration, not a computability oracle. -/
noncomputable def iterate (p : Procedure ea ea f) (q : Polynomial ℕ)
    (hgrowth : ∀ n a i,i≤n→(ea ((f^[i]) a)).length≤q.eval (n+(ea a).length)) :
    Procedure (prodCode (fun n=>List.replicate n true) ea) ea (fun x=>(f^[x.1]) x.2) where
  K:=p.inplace.K ⊕ Fin 4
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inl p.inplace.input
  program:=.seq (unquoteMove (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3))
    (.seq (moveWord (Sum.inr 0) (Sum.inl p.inplace.input) (Sum.inr 2))
      (.loop (Sum.inr 1) (p.inplace.program.relabel Sum.inl) (p.inplace.program.relabel Sum.inl)))
  bound:=Polynomial.C 11*Polynomial.X+
    Polynomial.X*(p.inplace.bound.comp q+1)+Polynomial.C 9
  runs x:=by
    let r:=p.inplace
    let s : Store (r.K ⊕ Fin 4):=singletonStore (Sum.inr 0)
      (prodCode (fun n=>List.replicate n true) ea x)
    let u : Store (r.K ⊕ Fin 4):=Function.update (singletonStore (Sum.inr 0) (ea x.2))
      (Sum.inr 1) (List.replicate x.1 true)
    let v : Store (r.K ⊕ Fin 4):=sumStore (singletonStore r.input (ea x.2))
      (singletonStore 1 (List.replicate x.1 true))
    have hparse : Runs (unquoteMove (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)) s u
        (7*x.1+6) := by
      have hh:=unquoteMove_runs (Sum.inr 0 : r.K ⊕ Fin 4) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (List.replicate x.1 true) (ea x.2) s (by simp [s,singletonStore,prodCode,pairBits])
        (by simp [s,singletonStore]) (by simp [s,singletonStore])
      convert hh using 1
      · funext k; cases k with
        | inl k => simp [s,u,singletonStore,Function.update]
        | inr k => fin_cases k <;> simp [s,u,singletonStore,Function.update]
      · simp
    have hmove : Runs (moveWord (Sum.inr 0) (Sum.inl r.input) (Sum.inr 2)) u v
        (4*(ea x.2).length+2) := by
      let emb : Fin 3 ↪ r.K ⊕ Fin 4 :=
        ⟨fun k=>if k=0 then Sum.inr 0 else if k=1 then Sum.inl r.input else Sum.inr 2,
          by intro a b; fin_cases a <;> fin_cases b <;> simp⟩
      have emb0 : emb 0=Sum.inr 0 := rfl
      have emb1 : emb 1=Sum.inl r.input := rfl
      have emb2 : emb 2=Sum.inr 2 := rfl
      have hh:=(moveWord_runs (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) (ea x.2)).relabel
        emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
      -- A framed move has the counter outside its three touched registers.
      have hs' : overlay emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
          (singletonStore 0 (ea x.2))=u := by
        funext k
        cases k with
        | inl k =>
          by_cases hk : k=r.input
          · subst k
            have h:=overlay_at emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
              (singletonStore 0 (ea x.2)) 1
            simpa [emb0,emb1,emb2,u,singletonStore] using h
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2,Ne.symm hk])]
            simp [u,singletonStore]
        | inr k =>
          fin_cases k
          · simpa [emb0,emb1,emb2,u,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 0 (ea x.2)) 0
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [u,singletonStore]
          · simpa [emb0,emb1,emb2,u,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 0 (ea x.2)) 2
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [u,singletonStore]
      have ht' : overlay emb (singletonStore (Sum.inr 1) (List.replicate x.1 true))
          (singletonStore 1 (ea x.2))=v := by
        funext k
        cases k with
        | inl k =>
          by_cases hk : k=r.input
          · subst k
            simpa [emb0,emb1,emb2,v,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 1 (ea x.2)) 1
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2,Ne.symm hk])]
            simp [v,singletonStore,hk]
        | inr k =>
          fin_cases k
          · simpa [emb0,emb1,emb2,v,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 1 (ea x.2)) 0
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [v,singletonStore]
          · simpa [emb0,emb1,emb2,v,singletonStore] using overlay_at emb
              (singletonStore (Sum.inr 1) (List.replicate x.1 true)) (singletonStore 1 (ea x.2)) 2
          · rw [overlay_outside _ _ _ _ (by intro i; fin_cases i <;> simp [emb0,emb1,emb2])]
            simp [v,singletonStore]
      rw [hs',ht'] at hh
      simpa [moveWord,reverseMove,Program.relabel,emb0,emb1,emb2] using hh
    obtain ⟨cl,hcl,hl⟩:=iterate_loop_runs r rfl (1 : Fin 4) x.1 x.2
      (q.eval (x.1+(ea x.2).length)) (hgrowth x.1 x.2)
      (singletonStore 1 (List.replicate x.1 true)) (by simp [singletonStore])
    have hfinal : sumStore (singletonStore r.input (ea ((f^[x.1]) x.2)))
        (Function.update (singletonStore (1 : Fin 4) (List.replicate x.1 true)) 1 [])=
        singletonStore (Sum.inl r.input) (ea ((f^[x.1]) x.2)) := by
      rw [sumStore_singleton_left]
      congr 1
      funext k; fin_cases k <;> simp [singletonStore,Function.update]
    rw [hfinal] at hl
    refine ⟨cl+(4*(ea x.2).length+2)+(7*x.1+6),?_,
      Runs.seq hparse (Runs.seq hmove hl)⟩
    let L:=(prodCode (fun n=>List.replicate n true) ea x).length
    have hx : x.1+(ea x.2).length≤L:=by simp only [L,prodCode,pairBits_length,List.length_replicate]; omega
    have hm:=eval_nat_mono r.bound (eval_nat_mono q hx)
    dsimp only at hm
    have hmul:=Nat.mul_le_mul (by omega : x.1≤L) (Nat.add_le_add_right hm 1)
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_comp]
    change cl+(4*(ea x.2).length+2)+(7*x.1+6)≤11*L+L*(r.bound.eval (q.eval L)+1)+9
    omega
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackFold
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α : Type}
def scanStep (f g : α→α) : List Bool×α→List Bool×α
  | ([],a)=>([],a)
  | (b::bs,a)=>(bs,if b then g a else f a)

def bitAction (f g : α→α) (a : α) (b : Bool) : α := if b then g a else f a

lemma scanStep_iterate (f g : α→α) (i : ℕ) (xs : List Bool) (a : α) :
    (scanStep f g)^[i] (xs,a)=(xs.drop i,(xs.take i).foldl (bitAction f g) a) := by
  induction i generalizing xs a with
  | zero=>simp
  | succ i ih=>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil=>simpa [scanStep] using ih [] a
    | cons b bs=>simpa [scanStep,bitAction] using ih bs (if b then g a else f a)

lemma foldl_measure {m : α→ℕ} {f g : α→α} {c : ℕ}
    (hf : ∀a,m (f a)≤ m a+c) (hg : ∀a,m (g a)≤ m a+c) (xs : List Bool) (a : α) :
    m (xs.foldl (bitAction f g) a)≤ m a+xs.length*c := by
  induction xs generalizing a with
  | nil=>simp
  | cons b bs ih=>
    simp only [List.foldl_cons,List.length_cons]
    have hh : m (bitAction f g a b)≤ m a+c:=by cases b <;> simp [bitAction,hf,hg]
    have hi:=ih (bitAction f g a b)
    nlinarith

namespace Procedure
variable {ea : α→List Bool} {f g : α→α}
noncomputable def scan (p : Procedure ea ea f) (q : Procedure ea ea g) :
    Procedure (prodCode id ea) (prodCode id ea) (scanStep f g) := by
  let fst:=first (id : List Bool→List Bool) ea
  let snd:=second (id : List Bool→List Bool) ea
  let upd:=(choose p q).comp ((head.comp fst).pair snd)
  let body:=(tail.comp fst).pair upd
  let pp:=(choose body (identity (prodCode id ea))).comp
    ((isEmpty.comp fst).pair (identity (prodCode id ea)))
  exact pp.congrFun (by
    rintro ⟨xs,a⟩
    cases xs <;> rfl)

/-- Fold a variable Boolean word. The bound covers every actual intermediate
state; all pairing, data movement and loop iterations are charged. -/
noncomputable def foldBits (p : Procedure ea ea f) (q : Procedure ea ea g)
    (bound : Polynomial ℕ)
    (hsize : ∀ (xs : List Bool) a i,(ea ((xs.take i).foldl (bitAction f g) a)).length≤
      bound.eval (xs.length+(ea a).length)) :
    Procedure (prodCode id ea) ea (fun x=>x.1.foldl (bitAction f g) x.2) := by
  let s:=scan p q
  let rep:=s.iterate (Polynomial.C 2*Polynomial.X+1+bound) (by
    intro n x i _
    rw [scanStep_iterate]
    simp only [prodCode,pairBits_length,id_eq,List.length_drop]
    have hs:=hsize x.1 x.2 i
    have hm:=eval_nat_mono bound (by omega :
      x.1.length+(ea x.2).length≤n+(2*x.1.length+(ea x.2).length+1))
    dsimp only at hm
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_one]
    omega)
  let start:=(length.comp (first (id : List Bool→List Bool) ea)).pair (identity (prodCode id ea))
  exact ((second (id : List Bool→List Bool) ea).comp (rep.comp start)).congrFun (by
    rintro ⟨xs,a⟩
    change ((scanStep f g)^[xs.length] (xs,a)).2=xs.foldl (bitAction f g) a
    rw [scanStep_iterate,List.take_length])

noncomputable def foldBitsLinear (p : Procedure ea ea f) (q : Procedure ea ea g) (c : ℕ)
    (hf : ∀a,(ea (f a)).length≤(ea a).length+c)
    (hg : ∀a,(ea (g a)).length≤(ea a).length+c) :
    Procedure (prodCode id ea) ea (fun x=>x.1.foldl (bitAction f g) x.2) :=
  foldBits p q (Polynomial.C (c+1)*Polynomial.X) (by
    intro xs a i
    have hh:=foldl_measure (m:=fun a=>(ea a).length) (f:=f) (g:=g) (c:=c) hf hg (xs.take i) a
    have hl : (xs.take i).length≤xs.length:=by simp only [List.length_take];omega
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    nlinarith)
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackNaturals
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
lemma binaryValue_bits (n : ℕ) : binaryValue n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b <;> simp [binaryValue,ih,Nat.bit,Nat.add_comm]

lemma incrementWord_bits (n : ℕ) : incrementWord n.bits=(n+1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b
    · simp only [incrementWord,Nat.bit_false,Nat.bit1_bits]
    · simp only [incrementWord,ih,Nat.bit_true]
      rw [show 2*n+1+1=2*(n+1) by omega,Nat.bit0_bits (n+1) (by omega)]

abbrev unaryCode (n : ℕ) := List.replicate n true
namespace Procedure
noncomputable def successor : Procedure Nat.bits Nat.bits Nat.succ where
  K:=Fin 3
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=0
  output:=0
  program:=increment 0 1 2
  bound:=Polynomial.C 6*Polynomial.X+Polynomial.C 6
  runs n:=by
    have hh:=increment_runs (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
      (singletonStore 0 n.bits) (by simp [singletonStore]) (by simp [singletonStore])
    refine ⟨6*carryCount n.bits+6,?_,?_⟩
    · have hl:=carryCount_le_length n.bits
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      omega
    · simpa [singletonStore,incrementWord_bits] using hh

noncomputable def unarySuccessor : Procedure unaryCode unaryCode Nat.succ where
  K:=Unit
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=()
  output:=()
  program:=.push () true
  bound:=1
  runs n:=by
    refine ⟨1,by simp,?_⟩
    simpa [singletonStore,unaryCode,List.replicate_succ] using
      Runs.push (singletonStore () (unaryCode n)) () true

/-- Unary-to-binary conversion charges every carry and all word moves. -/
noncomputable def unaryToBits : Procedure unaryCode Nat.bits id := by
  let p:=successor.iterate (Polynomial.X+1) (by
    intro n a i hi
    have hlen : (a+i).bits.length≤a.bits.length+i := by
      clear hi
      induction i with
      | zero => simp
      | succ i ih =>
        have h:=incrementWord_length (a+i).bits
        rw [incrementWord_bits] at h
        simpa only [Nat.add_assoc] using (h.trans (Nat.add_le_add_right ih 1))
    simpa only [Function.iterate_succ_apply',Function.iterate_succ_apply,
      Nat.succ_iterate,Nat.size_eq_bits_len,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one] using (hlen.trans (by omega : a.bits.length+i≤n+a.bits.length+1)))
  exact (p.comp ((identity unaryCode).pair (constant unaryCode Nat.bits 0))).congrFun
    (by intro n; simp [Nat.succ_iterate])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackBinaryBasics
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
lemma binaryValue_append (xs ys : List Bool) :
    binaryValue (xs++ys)=binaryValue xs+2^xs.length*binaryValue ys := by
  induction xs with
  | nil=>simp [binaryValue]
  | cons b bs ih=>
    simp only [List.cons_append,List.length_cons,binaryValue,ih,pow_succ]
    ring

lemma bigEndian_value (xs : List Bool) (a : ℕ) :
    xs.foldl (bitAction (fun n=>2*n) (fun n=>2*n+1)) a=
      binaryValue xs.reverse+2^xs.length*a := by
  induction xs generalizing a with
  | nil=>simp [binaryValue]
  | cons b bs ih=>
    simp only [List.foldl_cons,ih,List.reverse_cons,binaryValue_append,
      List.length_reverse,List.length_cons,pow_succ]
    cases b <;> simp [bitAction,binaryValue] <;> ring

lemma double_bits_length (n : ℕ) : (2*n).bits.length≤n.bits.length+1 := by
  by_cases h : n=0
  · subst n;simp
  · rw [Nat.bit0_bits n h,List.length_cons]
lemma doubleOne_bits_length (n : ℕ) : (2*n+1).bits.length≤n.bits.length+1 := by
  rw [Nat.bit1_bits,List.length_cons]

namespace Procedure
noncomputable def double : Procedure Nat.bits Nat.bits (fun n=>2*n) where
  K:=Unit
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=()
  output:=()
  program:=.cases () .skip (.seq (.push () false) (.push () false))
    (.seq (.push () true) (.push () false))
  bound:=Polynomial.C 3
  runs n:=by
    by_cases hn : n=0
    · subst n
      refine ⟨2,by simp,?_⟩
      exact Runs.cases_nil (by simp [singletonStore]) (Runs.skip _)
    · have he : n.bits≠[]:=by
        intro h
        have hv:=binaryValue_bits n
        rw [h] at hv
        exact hn hv.symm
      cases hb : n.bits with
      | nil=>exact (he hb).elim
      | cons b bs=>
        have hout : (2*n).bits=false::b::bs:=by rw [Nat.bit0_bits n hn,hb]
        have hbody : Runs (.seq (.push () b) (.push () false))
            (singletonStore () bs) (singletonStore () (false::b::bs)) 2:=by
          have hh:=Runs.seq (Runs.push (singletonStore () bs) () b)
            (Runs.push (singletonStore () (b::bs)) () false)
          simpa only [singletonStore,Function.update_self,Function.update_idem] using hh
        refine ⟨3,by simp,?_⟩
        rw [hout]
        cases b
        · exact Runs.cases_false (xs:=bs) (by simp [singletonStore]) (by simpa [singletonStore] using hbody)
        · exact Runs.cases_true (xs:=bs) (by simp [singletonStore]) (by simpa [singletonStore] using hbody)

noncomputable def doubleOne : Procedure Nat.bits Nat.bits (fun n=>2*n+1) :=
  (prepend Nat.bits [true]).result (by intro n;simp only [List.singleton_append,Nat.bit1_bits,id_eq])

/-- Canonicalize a binary word, charging a linear-growth bit fold. -/
noncomputable def normalize : Procedure (id : List Bool→List Bool) Nat.bits binaryValue := by
  let p:=foldBitsLinear double doubleOne 1 double_bits_length doubleOne_bits_length
  let start:=reverse.pair (constant (id : List Bool→List Bool) Nat.bits 0)
  exact (p.comp start).congrFun (by intro xs;simp [bigEndian_value])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackUnary
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

lemma pred_iterate_word (i n : ℕ) : (fun k=>k-1)^[i] n=n-i := by
  induction i with
  | zero=>simp
  | succ i ih=>
    rw [Function.iterate_succ_apply',ih,Nat.sub_sub]

namespace Procedure
noncomputable def unaryAdd : Procedure (prodCode unaryCode unaryCode) unaryCode
    (fun x=>x.1+x.2) :=
  (unarySuccessor.iterate Polynomial.X (by
    intro n a i hi
    simp only [Nat.succ_iterate,unaryCode,List.length_replicate,Polynomial.eval_X]
    omega)).congrFun (by intro x;simp [Nat.succ_iterate,Nat.add_comm])

noncomputable def unaryPred : Procedure unaryCode unaryCode (fun n=>n-1) :=
  (tail.precompose unaryCode).result (by intro n;simp [unaryCode])

noncomputable def unarySub : Procedure (prodCode unaryCode unaryCode) unaryCode
    (fun x=>x.1-x.2) := by
  let p:=unaryPred.iterate Polynomial.X (by
    intro n a i _
    simp only [pred_iterate_word,unaryCode,List.length_replicate,Polynomial.eval_X]
    omega)
  exact (p.comp (swap unaryCode unaryCode)).congrFun (by intro x;simp [pred_iterate_word])

noncomputable def unaryZero : Procedure unaryCode boolCode (fun n=>decide (n=0)) :=
  (isEmpty.precompose unaryCode).congrFun (by intro n;simp [unaryCode])

noncomputable def unaryLe : Procedure (prodCode unaryCode unaryCode) boolCode
    (fun x=>decide (x.1≤x.2)) :=
  (unaryZero.comp unarySub).congrFun (by intro x;simp only [Function.comp_apply,decide_eq_decide];omega)
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackSums
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

def sumCode {α β : Type} (ea : α→List Bool) (eb : β→List Bool) : α⊕β→List Bool
  | .inl a=>false::ea a
  | .inr b=>true::eb b

namespace Procedure
variable {α β γ : Type} {ea : α→List Bool} {eb : β→List Bool} {ec : γ→List Bool}
    {f : α→γ} {g : β→γ}
noncomputable def casesSum (p : Procedure ea ec f) (q : Procedure eb ec g) :
    Procedure (sumCode ea eb) ec (Sum.elim f g) where
  K:=(p.K ⊕ q.K) ⊕ Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.cases (Sum.inr 0) .skip
    (p.shared.program.relabel (leftPublic p.K q.K))
    (q.shared.program.relabel (rightPublic p.K q.K))
  bound:=p.shared.bound+q.shared.bound+1
  runs x:=by
    cases x with
    | inl a=>
      have hpmono:=eval_nat_mono p.shared.bound (Nat.le_succ (ea a).length)
      obtain ⟨c,hc,hd⟩:=p.shared.runs a
      have hh:=hd.relabel (leftPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : leftPublic p.K q.K p.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hpmono).trans (Nat.le_add_right _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (false::ea a)) (Sum.inr 0) (ea a)=singletonStore (Sum.inr 0) (ea a):=by
          simp [singletonStore]
        simpa only [hu,sumCode] using Runs.cases_false (p:=Program.skip)
          (r:=q.shared.program.relabel (rightPublic p.K q.K))
          (xs:=ea a) (s:=singletonStore (Sum.inr 0) (false::ea a)) (by simp [singletonStore])
          (by rw [hu];exact hh)
    | inr b=>
      have hqmono:=eval_nat_mono q.shared.bound (Nat.le_succ (eb b).length)
      obtain ⟨c,hc,hd⟩:=q.shared.runs b
      have hh:=hd.relabel (rightPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : rightPublic p.K q.K q.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hqmono).trans (Nat.le_add_left _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (true::eb b)) (Sum.inr 0) (eb b)=singletonStore (Sum.inr 0) (eb b):=by
          simp [singletonStore]
        simpa only [hu,sumCode] using Runs.cases_true (p:=Program.skip)
          (q:=p.shared.program.relabel (leftPublic p.K q.K))
          (xs:=eb b) (s:=singletonStore (Sum.inr 0) (true::eb b)) (by simp [singletonStore])
          (by rw [hu];exact hh)
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackTestBit
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
namespace Procedure
noncomputable def dropWord : Procedure (prodCode unaryCode (id : List Bool→List Bool)) id
    (fun x=>x.2.drop x.1):=by
  refine (tail.iterate Polynomial.X ?_).congrFun ?_
  · intro n xs i hi
    have h : (List.tail^[i] xs).length≤xs.length:=by
      induction i with
      | zero=>rfl
      | succ i ih=>
        rw [Function.iterate_succ_apply']
        simp only [List.length_tail]
        omega
    simp only [Polynomial.eval_X,id_eq]
    exact h.trans (Nat.le_add_left _ _)
  · rintro ⟨n,xs⟩
    change List.tail^[n] xs=xs.drop n
    induction n with
    | zero=>rfl
    | succ n ih=> rw [Function.iterate_succ_apply',ih,List.tail_drop]
noncomputable def testBit : Procedure (prodCode Nat.bits unaryCode) boolCode
    (fun x=>x.1.testBit x.2):=by
  let p:=head.comp (dropWord.comp
    ((second Nat.bits unaryCode).pair ((identity (id : List Bool→List Bool)).precompose Nat.bits |>.comp
      (first Nat.bits unaryCode))))
  refine p.congrFun ?_
  intro x
  change (x.1.bits.drop x.2).headD false=x.1.testBit x.2
  rw [Nat.testBit_eq_inth,List.headD_eq_head?_getD,List.head?_drop]
  rfl
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackListCode
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β : Type}
def listCode (ea : α→List Bool) : List α→List Bool
  | []=>[false]
  | a::as=>true::pairBits (ea a) (listCode ea as)

def emptyCode (_ : Unit) : List Bool := []

def listView : List α→Unit⊕(α×List α)
  | []=>.inl ()
  | a::as=>.inr (a,as)

lemma listCode_length_cons (ea : α→List Bool) (a : α) (as : List α) :
    (listCode ea (a::as)).length=2*(ea a).length+2+(listCode ea as).length := by
  simp [listCode,pairBits_length];omega

lemma listCode_length_append (ea : α→List Bool) (xs ys : List α) :
    (listCode ea (xs++ys)).length+1=(listCode ea xs).length+(listCode ea ys).length := by
  induction xs with
  | nil=>simp [listCode,Nat.add_comm]
  | cons a as ih=>simp only [List.cons_append,listCode_length_cons];omega

lemma listCode_length_rev (ea : α→List Bool) (xs : List α) :
    (listCode ea xs.reverse).length=(listCode ea xs).length := by
  induction xs with
  | nil=>rfl
  | cons a as ih=>
    rw [List.reverse_cons]
    have hh:=listCode_length_append ea as.reverse [a]
    simp only [listCode_length_cons,ih] at hh ⊢
    have hz : (listCode ea []).length=1:=rfl
    omega

lemma listCode_length_pos (ea : α→List Bool) (xs : List α) : 0<(listCode ea xs).length := by
  cases xs <;> simp [listCode]

lemma list_length_le_code (ea : α→List Bool) (xs : List α) : xs.length≤(listCode ea xs).length := by
  induction xs with
  | nil=>simp
  | cons a as ih=>simp only [List.length_cons,listCode_length_cons];omega

lemma code_le_of_mem (ea : α→List Bool) {a : α} {xs : List α} (h : a∈xs) :
    (ea a).length≤(listCode ea xs).length := by
  induction xs with
  | nil=>simp at h
  | cons b bs ih=>
    rw [List.mem_cons] at h
    rw [listCode_length_cons]
    rcases h with h|h
    · subst b;omega
    · have hh:=ih h;omega

namespace Procedure
variable (ea : α→List Bool)
noncomputable def listUncons : Procedure (listCode ea)
    (sumCode emptyCode (prodCode ea (listCode ea))) listView :=
  (identity (listCode ea)).result (by intro xs;cases xs <;> rfl)

noncomputable def listCons : Procedure (prodCode ea (listCode ea)) (listCode ea)
    (fun x=>x.1::x.2) :=
  (prepend (prodCode ea (listCode ea)) [true]).result (by intro x;rfl)

noncomputable def listHead (d : α) : Procedure (listCode ea) ea (fun xs=>xs.headD d) :=
  ((casesSum (constant emptyCode ea d) (first ea (listCode ea))).comp (listUncons ea)).congrFun
    (by intro xs;cases xs <;> rfl)

noncomputable def listTail : Procedure (listCode ea) (listCode ea) List.tail :=
  ((casesSum (constant emptyCode (listCode ea) []) (second ea (listCode ea))).comp
    (listUncons ea)).congrFun (by intro xs;cases xs <;> rfl)

noncomputable def listEmpty : Procedure (listCode ea) boolCode List.isEmpty :=
  ((casesSum (constant emptyCode boolCode true) (constant (prodCode ea (listCode ea)) boolCode false)).comp
    (listUncons ea)).congrFun (by intro xs;cases xs <;> rfl)
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackListFold
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β : Type}

def listScan (f : α×β→β) : List α×β→List α×β
  | ([],b)=>([],b)
  | (a::as,b)=>(as,f (a,b))

lemma listScan_iterate (f : α×β→β) (i : ℕ) (xs : List α) (b : β) :
    (listScan f)^[i] (xs,b)=(xs.drop i,(xs.take i).foldl (fun b a=>f (a,b)) b) := by
  induction i generalizing xs b with
  | zero=>simp
  | succ i ih=>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil=>simpa [listScan] using ih [] b
    | cons a as=>simpa [listScan] using ih as (f (a,b))

lemma listCode_length_drop_le (ea : α→List Bool) (i : ℕ) (xs : List α) :
    (listCode ea (xs.drop i)).length≤(listCode ea xs).length := by
  have hh:=listCode_length_append ea (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at hh
  have hp:=listCode_length_pos ea (xs.take i)
  omega

lemma listCode_length_take_le (ea : α→List Bool) (i : ℕ) (xs : List α) :
    (listCode ea (xs.take i)).length≤(listCode ea xs).length := by
  have hh:=listCode_length_append ea (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at hh
  have hp:=listCode_length_pos ea (xs.drop i)
  omega

namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool} {f : α×β→β}
noncomputable def listScanP (d : α) (p : Procedure (prodCode ea eb) eb f) :
    Procedure (prodCode (listCode ea) eb) (prodCode (listCode ea) eb) (listScan f) := by
  let xs:=first (listCode ea) eb
  let b:=second (listCode ea) eb
  let upd:=((listTail ea).comp xs).pair (p.comp (((listHead ea d).comp xs).pair b))
  exact ((choose upd (identity (prodCode (listCode ea) eb))).comp
    (((listEmpty ea).comp xs).pair (identity (prodCode (listCode ea) eb)))).congrFun
      (by rintro ⟨xs,b⟩;cases xs <;> rfl)

noncomputable def foldList (d : α) (p : Procedure (prodCode ea eb) eb f)
    (bound : Polynomial ℕ)
    (hsize : ∀ (xs : List α) b i,
      (eb ((xs.take i).foldl (fun b a=>f (a,b)) b)).length≤
        bound.eval ((listCode ea xs).length+(eb b).length)) :
    Procedure (prodCode (listCode ea) eb) eb (fun x=>x.1.foldl (fun b a=>f (a,b)) x.2) := by
  let s:=listScanP d p
  let rep:=s.iterate (Polynomial.C 2*Polynomial.X+1+bound) (by
    intro n x i _
    rw [listScan_iterate]
    simp only [prodCode,pairBits_length]
    have hs:=hsize x.1 x.2 i
    have hl:=listCode_length_drop_le ea i x.1
    have hm:=eval_nat_mono bound (by omega :
      (listCode ea x.1).length+(eb x.2).length≤n+(2*(listCode ea x.1).length+(eb x.2).length+1))
    dsimp only at hm
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_one]
    omega)
  let wc:=(length.precompose (listCode ea)).comp (first (listCode ea) eb)
  exact ((second (listCode ea) eb).comp (rep.comp (wc.pair (identity (prodCode (listCode ea) eb))))).congrFun
    (by
      rintro ⟨xs,b⟩
      change ((listScan f)^[(listCode ea xs).length] (xs,b)).2=xs.foldl (fun b a=>f (a,b)) b
      rw [listScan_iterate,List.take_of_length_le (list_length_le_code ea xs)])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.RationalHitting.ListProcedures
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

def padEmpty (w : List Bool) : Procedure _root_.id _root_.id
    (fun a : List Bool => if a=[] then w else a) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (pushWord () w) .skip .skip
  bound := TimeBound.variable+TimeBound.const (2*w.length+3)
  correct a := by
    cases a with
    | nil =>
      refine ⟨1+(2*w.length+1),by simp,?_⟩
      have h := eval_pushWord () w (single () [])
      simp only [single_self,List.append_nil] at h
      have e : update (single () []) () w=single () w := by simp [single]
      rw [e] at h
      exact Eval.branchNone (by simp) h
    | cons b a =>
      refine ⟨2,by simp; omega,?_⟩
      cases b
      · exact Eval.branchFalse (ls:=a) (by simp [single]) (Eval.skip _)
      · exact Eval.branchTrue (ls:=a) (by simp [single]) (Eval.skip _)
  size a := by split_ifs <;> simp_all <;> omega

def wordEmpty : Procedure _root_.id boolCode (fun a : List Bool => a.isEmpty) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (.push () true) (.seq (clear ()) (.push () false))
    (.seq (clear ()) (.push () false))
  bound := 2*TimeBound.variable+4
  correct a := by
    cases a with
    | nil =>
      refine ⟨2,by simp,?_⟩
      have h : Eval (.push () true) (single () []) (single () (boolCode true)) 1 := by
        simpa [single,boolCode] using Eval.push () true (single () [])
      exact Eval.branchNone (by simp) h
    | cons b a =>
      have h := Eval.seq (eval_clear_single () (b::a)) (Eval.push () false (fun _ : Unit => []))
      have h' : Eval (.seq (clear ()) (.push () false)) (single () (b::a))
          (single () (boolCode false)) (2*(b::a).length+3) := by
        convert h using 1 <;> simp [single,boolCode]; omega
      refine ⟨1+(2*(b::a).length+3),by simp; omega,?_⟩
      cases b
      · exact Eval.branchFalse (ls:=a) (by simp [single]) h'
      · exact Eval.branchTrue (ls:=a) (by simp [single]) h'
  size a := by simp

end Procedure

namespace Feasible
variable {A : Type} (ca : A → List Bool)

theorem listUncons (z : A) : Feasible (listCode ca) (pairCode ca (listCode ca))
    (fun a => (a.headD z,a.tail)) := by
  refine (show Feasible _root_.id _root_.id _ from ⟨Procedure.padEmpty (codeWord (ca z))⟩).recode
    _ _ _ (listCode ca) (by intro a; rfl) ?_
  intro a
  cases a with
  | nil => simp [pairCode]
  | cons b a =>
    have hne : codeWord (ca b)++listCode ca a≠[] := by
      intro h
      have := congrArg List.length h
      simp at this
    simp [pairCode,hne]

theorem listTail (z : A) : Feasible (listCode ca) (listCode ca) List.tail :=
  (snd ca (listCode ca)).comp (listUncons ca z)

theorem listHeadD (z : A) : Feasible (listCode ca) ca (fun a => a.headD z) :=
  (fst ca (listCode ca)).comp (listUncons ca z)

end Feasible

lemma listCode_tail_le {A : Type} (ca : A → List Bool) (a : List A) :
    (listCode ca a.tail).length≤(listCode ca a).length := by
  cases a <;> simp

lemma listCode_iterate_tail_le {A : Type} (ca : A → List Bool) (a : List A) (n : ℕ) :
    (listCode ca (List.tail^[n] a)).length≤(listCode ca a).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (listCode_tail_le ca _).trans ih

namespace Poly
variable {A : Type} [Coding A]

@[fun_prop] theorem listTail [Inhabited A] : Poly (List.tail : List A → List A) :=
  Feasible.listTail code default
@[fun_prop] theorem listHeadD (z : A) : Poly (fun a : List A => a.headD z) :=
  Feasible.listHeadD code z

theorem iterate {f : A → A} (hf : Poly f) (Q : TimeBound)
    (hQ : ∀ (n : ℕ) (a : A) (i : ℕ), i≤n →
      (code (f^[i] a)).length≤Q.eval ((pairCode unaryCode code (n,a)).length+1)) :
    Poly (fun a : Unary×A => f^[a.1.val] a.2) :=
  (Feasible.iterate hf Q hQ).recode _ _ _ (fun a => (a.1.val,a.2))
    (by intro a; rfl) (by intro a; rfl)

theorem listDrop [Inhabited A] : Poly (fun a : Unary×List A => a.2.drop a.1.val) := by
  have hh := (listTail (A:=A)).iterate TimeBound.variable (by
    intro n a i hi
    have h := listCode_iterate_tail_le (code : A → List Bool) a i
    simp only [TimeBound.eval_variable,pairCode_length,unaryCode_length]
    change (listCode code (List.tail^[i] a)).length≤_ at ⊢
    change _≤2*n+1+(listCode code a).length+1
    omega)
  refine hh.of_eq ?_
  intro a
  exact List.tail_iterate _ _

theorem listGetD [Inhabited A] (z : A) :
    Poly (fun a : Unary×List A => (a.2.drop a.1.val).headD z) :=
  (listHeadD z).comp listDrop

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

/-- Count record delimiters, skipping both the escape bit and payload bit. -/
def recordCount : List Bool → ℕ
  | [] => 0
  | true::w => recordCount w+1
  | false::[] => 0
  | false::_::w => recordCount w

@[simp] lemma recordCount_false (w : List Bool) : recordCount (false::w)=recordCount w.tail := by
  cases w <;> rfl

def countRecordsBody : Program (Fin 2) :=
  .branch 0 .skip (.seq (.drop 0) (.drop 0)) (.seq (.drop 0) (.push 1 true))

namespace Procedure

end Procedure
namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly
variable {A B C : Type} [Coding A] [Coding B] [Coding C]

end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.SignedArithmetic
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

def differenceSign : Program (Fin 5) := .seq signedDifference (clear 0)

lemma eval_differenceSign (a b : ℕ) : ∃ t≤200*(a.bits.length+b.bits.length+1),
    Eval differenceSign (both (0 : Fin 5) 1 a.bits b.bits)
      (single 3 [decide (a<b)]) t := by
  obtain ⟨t,ht,he⟩ := eval_difference_base a b
  have hc := eval_clear_both (by decide : (0 : Fin 5)≠3)
    (((a:ℤ)-(b:ℤ)).natAbs).bits [decide (a<b)]
  have hl := difference_bits_length a b
  exact ⟨1+t+(2*(((a:ℤ)-(b:ℤ)).natAbs).bits.length+1),by omega,Eval.seq he hc⟩

namespace Procedure

def differenceSign : Procedure (pairCode Nat.bits Nat.bits) boolCode
    (fun a => decide (a.1<a.2)) :=
  fromBinary StackLanguage.differenceSign 0 1 3 (by decide) (200*TimeBound.variable)
    (by intro a b; simpa [boolCode] using eval_differenceSign a b) (by intro a b;simp;omega)

end Procedure
namespace Poly

@[fun_prop] theorem natDifferenceAbs : Poly (fun a : ℕ×ℕ => ((a.1:ℤ)-(a.2:ℤ)).natAbs) :=
  ⟨Procedure.differenceAbs⟩
@[fun_prop] theorem natLt : Poly (fun a : ℕ×ℕ => decide (a.1<a.2)) := ⟨Procedure.differenceSign⟩

@[fun_prop] theorem natDifference : Poly (fun a : ℕ×ℕ => (a.1:ℤ)-(a.2:ℤ)) := by
  have h := Feasible.pair natLt natDifferenceAbs
  refine h.recode _ _ _ _root_.id (by intro a;rfl) ?_
  intro a
  change pairCode boolCode Nat.bits (decide (a.1<a.2),_) = intCode _
  have hsign : decide (a.1<a.2)=decide ((a.1:ℤ)-(a.2:ℤ)<0) := by
    simp only [sub_neg, Int.ofNat_lt]
  simp only [intCode,hsign, id_eq]

@[fun_prop] theorem intSign : Poly (fun a : ℤ => decide (a<0)) :=
  (Feasible.fst boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)
@[fun_prop] theorem intAbs : Poly (Int.natAbs : ℤ → ℕ) :=
  (Feasible.snd boolCode Nat.bits).recode _ _ _ (fun a : ℤ => (decide (a<0),a.natAbs))
    (by intro a;rfl) (by intro a;rfl)

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

def positivePart (z : ℤ) : ℕ := if decide (z<0) then 0 else z.natAbs

namespace Poly

@[fun_prop] theorem positivePart_poly : Poly StackLanguage.positivePart := by
  unfold StackLanguage.positivePart
  fun_prop

@[fun_prop] theorem natZero : Poly (fun a : ℕ => decide (a=0)) := by
  refine (show Feasible _root_.id boolCode _ from ⟨Procedure.wordEmpty⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) ?_
  intro a
  change boolCode a.bits.isEmpty = boolCode (decide (a=0))
  by_cases h : a=0
  · simp [h]
  · have hh : a.bits≠[] := by
      intro e
      have he := congrArg wordValue e
      simp only [wordValue_bits,wordValue] at he
      exact h he
    cases he : a.bits with
    | nil => exact (hh he).elim
    | cons b w => simp [show a≠0 from h]

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Procedure

end Procedure

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.RationalHitting.UnaryArithmetic
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

namespace Procedure

def wordLength : Procedure _root_.id unaryCode List.length where
  Registers := Fin 2
  finite := inferInstance
  decEq := inferInstance
  input := 0
  output := 1
  program := unaryLength 0 1
  bound := 4*TimeBound.variable+1
  correct a := by
    refine ⟨4*a.length+1,by simp,?_⟩
    have hh := eval_unaryLength (a:=(0:Fin 2)) (b:=1) (by decide) (single 0 a)
    simpa [single,unaryCode] using hh
  size a := by simp [unaryCode];omega

end Procedure
namespace Poly

@[fun_prop] theorem natBitLength : Poly (fun a : ℕ => Unary.mk a.bits.length) :=
  (show Feasible _root_.id unaryCode List.length from ⟨Procedure.wordLength⟩).recode
    _ _ _ Nat.bits (by intro a;rfl) (by intro a;rfl)

end Poly
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Poly

end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.CellSparse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- A rectangular bit slice. Copies advance by `copyStride`, lanes by `laneStride`. -/
structure Port where
  /-- Starting assignment-bank position. -/
  base : ℕ
  /-- Distance between corresponding bits of consecutive copies. -/
  copyStride : ℕ
  /-- Distance between consecutive lanes in a copy. -/
  laneStride : ℕ
  deriving DecidableEq

/-- Number of a single bit in a repeated port. -/
def Port.atBit (p : Port) (copy lane : ℕ) : ℕ := p.base + copy * p.copyStride + lane * p.laneStride

/-- A one-copy private factor. A row is addressed in little-endian order by the
listed relative wire indices. A Boolean table passes or rejects the assignment.
A signed table toggles its sign on true rows. A gadget table counts its selected
position even if that position will later evaluate to the field scalar zero. -/
inductive Factor where
  | truth (wires : List ℕ) (rows : List Bool)
  | sign (wires : List ℕ) (negativeRows : List Bool)
  | gadget (wires : List ℕ) (position : List ℕ)
  | unary (wire : ℕ) (reportedUse : Port)
  deriving DecidableEq

/-- Route one term's original input lanes to the compact cable indexed by the
number of strictly earlier occurrences of that term in the selector word. -/
structure Route where
  /-- Term code whose copies use this route. -/
  term : ℕ
  /-- Number of lanes in each occurrence. -/
  lanes : ℕ
  /-- Port addressed by original copy index. -/
  original : Port
  /-- Port addressed by occurrence index within the term. -/
  compact : Port
  deriving DecidableEq

/-- Public descriptors for repeated local constraints. Concatenation is equality
on consecutive ranges. For a box, `id` selects private metadata stored once. -/
inductive Record where
  | zero (copies lanes : ℕ) (p : Port)
  | equal (copies lanes : ℕ) (src dst : Port)
  | box (id base copies stride : ℕ)
  | profile (copies : ℕ) (selector : Port) (selectorWidth : ℕ)
      (histogram : List ℕ) (routes : List Route)
  deriving DecidableEq

/-- A cell input provides a private box directory and the sparse public rows.
Multiplicity bits report the number of selected positions with a given gadget ID. -/
structure Directory where
  /-- Per-site private one-copy factor descriptions. -/
  boxes : List (List Factor)
  /-- Public wiring and profile descriptions. -/
  records : List Record
  /-- Little-endian bit addresses of the proposed count for each gadget ID. -/
  reportedCounts : List (List ℕ)
  deriving DecidableEq

/-- Read a little-endian nonnegative integer at an ordered list of bit addresses. -/
def word (bank : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: xs => (if bank a then 1 else 0) + 2 * word bank xs

/-- The bit addresses occupied by one copy of a contiguous or strided port. -/
def Port.lanes (p : Port) (copy width : ℕ) : List ℕ :=
  (List.range width).map (p.atBit copy)

/-- A profile's selected term at a copy. -/
def label (bank : ℕ → Bool) (selector : Port) (width i : ℕ) : ℕ :=
  word bank (selector.lanes i width)

/-- Number of occurrences strictly before the named copy. -/
def earlier (bank : ℕ → Bool) (selector : Port) (width term i : ℕ) : ℕ :=
  ((List.range i).map (label bank selector width)).count term

/-- All selector codes are in range, the advertised histogram is correct, and
the lanes of each selected term are in occurrence order on its compact cable. -/
def profileValid (bank : ℕ → Bool) (copies : ℕ) (selector : Port) (width : ℕ)
    (histogram : List ℕ) (routes : List Route) : Prop :=
  (∀ i < copies, label bank selector width i < histogram.length) ∧
  (∀ a : Fin histogram.length, earlier bank selector width a copies = histogram[a]) ∧
  ∀ r ∈ routes, r.term < histogram.length ∧ ∀ i < copies, label bank selector width i = r.term →
    ∀ lane < r.lanes, bank (r.original.atBit i lane) =
      bank (r.compact.atBit (earlier bank selector width r.term i) lane)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSemantics
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The two ends of every repeated interval carry the same bit. -/
def equalValid (bank : ℕ → Bool) (copies lanes : ℕ) (src dst : Port) : Prop :=
  ∀ i < copies, ∀ k < lanes, bank (src.atBit i k) = bank (dst.atBit i k)

/-- Unary zero pins give every padding bit one possible assignment. -/
def zeroValid (bank : ℕ → Bool) (copies lanes : ℕ) (p : Port) : Prop :=
  ∀ i < copies, ∀ k < lanes, bank (p.atBit i k) = false

/-- A successful local read may toggle the sign and may count one gadget position.
A false Boolean row, an absent truth-table row, or an incorrectly reported unary use
rejects the entire assignment. -/
def Factor.observe (f : Factor) (bank : ℕ → Bool) (offset copy : ℕ) : Option (Bool × Option ℕ) :=
  match f with
  | .truth wires rows =>
    if rows[word bank (wires.map (offset + ·))]? = some true then some (false, none) else none
  | .sign wires rows => rows[word bank (wires.map (offset + ·))]?.map (fun b => (b, none))
  | .gadget wires rows => rows[word bank (wires.map (offset + ·))]?.map (fun g => (false, some g))
  | .unary wire reportedUse =>
    if bank (offset + wire) = bank (reportedUse.atBit copy 0) then some (false, none) else none

/-- A factor occurrence in a particular copy of a private site description. -/
structure Occurrence where
  /-- The one-copy table whose row is read. -/
  factor : Factor
  /-- The first private bit of this box copy. -/
  offset : ℕ
  /-- Original copy number for the corresponding outer use bits. -/
  copy : ℕ
  deriving DecidableEq

/-- Expand the box metadata privately in record, copy, and factor order. -/
def Directory.occurrences (D : Directory) : List Occurrence :=
  D.records.flatMap fun r => match r with
  | .box id base copies stride => (List.range copies).flatMap fun i =>
      (D.boxes.getD id []).map (fun f => ⟨f, base + i * stride, i⟩)
  | _ => []

/-- Public rows constrain bit slots and certify that private directory references exist. -/
def Record.Valid (boxes : List (List Factor)) (bank : ℕ → Bool) : Record → Prop
  | .equal copies lanes src dst => equalValid bank copies lanes src dst
  | .zero copies lanes p => zeroValid bank copies lanes p
  | .box id _ _ _ => id < boxes.length
  | .profile copies s w hist routes => profileValid bank copies s w hist routes

/-- Read the list of sign and gadget observations, rejecting on the first absent row. -/
def Directory.observations (D : Directory) (bank : ℕ → Bool) : Option (List (Bool × Option ℕ)) :=
  D.occurrences.mapM fun occ => occ.factor.observe bank occ.offset occ.copy

/-- Each gadget position is checked against its proposed count, including positions
whose actual scalar in the finite field is zero. -/
def countsValid (bank : ℕ → Bool) (reported : List (List ℕ)) (obs : List (Bool × Option ℕ)) : Prop :=
  let ids := obs.filterMap Prod.snd
  (∀ a ∈ ids, a < reported.length) ∧
    ∀ a : Fin reported.length, ids.count a.val = word bank reported[a]

/-- Signed weight for one assignment of all ports and private wires. -/
noncomputable def Directory.weight (D : Directory) (bank : ℕ → Bool) : Int := by
  classical
  exact match D.observations bank with
  | none => 0
  | some obs => if (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs then
      if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The binary selector has at most one lane per explicitly supplied histogram entry. -/
def Record.ProfileWidthOK : Record → Prop
  | .profile _ _ w hist _ => w ≤ hist.length
  | _ => True

/-- Bound the number of selector-lane descriptors by the stored number of terms. -/
def Record.clipProfile : Record → Record
  | .profile c p w hist rs => .profile c p (min hist.length w) hist rs
  | r => r

/-- All selector widths in the directory can be recovered in unary from its stored histograms. -/
def Directory.ProfileWidths (D : Directory) : Prop := ∀ r ∈ D.records, r.ProfileWidthOK

/-- Directory whose public profile records have their widths clipped to the number of terms. -/
def Directory.clipProfiles (D : Directory) : Directory := {D with records := D.records.map Record.clipProfile}

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTape
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

open UniversalMachine

/-- Halting or two-head transition with a named successor state. -/
inductive Command (Q : Type*) where
  | halt (accept : Bool)
  | next (state : Q) (firstSymbol firstMove secondSymbol secondMove : Fin 3)

/-- The occupied nondeterministic branch slots of one table row. -/
inductive Choices (Q : Type*) where
  | stop
  | one (a : Command Q)
  | two (a b : Command Q)

/-- The commands available at each state and pair of scanned symbols. -/
abbrev Control (Q : Type*) := Q → Symbol → Symbol → Choices Q

variable {Q : Type*} [Fintype Q]

theorem card_pos (start : Q) : 0 < Fintype.card Q :=
  Fintype.card_pos_iff.mpr ⟨start⟩

noncomputable def number (start : Q) : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q start) ⟨0, card_pos start⟩)

noncomputable def target (start q : Q) : Fin (Fintype.card Q + 2) :=
  ⟨(number start q).val + 2, by have := (number start q).isLt; omega⟩

/-- Encode one named command as a universal-machine instruction. -/
noncomputable def instruction (start : Q) : Command Q → Instruction (Fintype.card Q)
  | .halt b => ⟨⟨if b then 1 else 0, by split <;> omega⟩, 0, 0, 0, 0⟩
  | .next q a d b e => ⟨target start q, a, d, b, e⟩

/-- Encode the occupied branch slots, preserving their multiplicities. -/
noncomputable def records (start : Q) : Choices Q → Branches (Fintype.card Q)
  | .stop => .stop
  | .one a => .one (instruction start a)
  | .two a b => .two (instruction start a) (instruction start b)

noncomputable def row (start : Q) (code : Control Q)
    (i : Fin (Fintype.card Q * 9)) : Branches (Fintype.card Q) :=
  records start (code ((number start).symm ⟨i.val / 9, by omega⟩)
    ⟨i.val % 9 / 3, by omega⟩ ⟨i.val % 3, by omega⟩)

/-- The physical table for a fixed finite control. -/
noncomputable abbrev compile (start : Q) (code : Control Q) : _root_.OAI.Computability.VPVNP.UniversalMachine.Program :=
  ⟨Fintype.card Q, List.ofFn (row start code), List.length_ofFn⟩

/-- Physical configuration of a named nonhalting state and its two tapes. -/
noncomputable def running (start q : Q) (t u : Turing.Tape Symbol) : Config (Fintype.card Q) :=
  ⟨target start q, t, u⟩

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStacks
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A bit list for each named stack, with its top at the head. -/
abbrev Stacks (K : Type*) := K → List Bool

variable {K Q : Type*} [DecidableEq K]

/-- A single deterministic, continuing instruction. The stored pop
continuation branches on its actual symbol. -/
inductive StackStep (code : StackCode K Q) : Q → Stacks K → Q → Stacks K → Prop
  | push {q s k b q'} (h : code q = .push k b q') :
      StackStep code q s q' (Function.update s k (b :: s k))
  | pop {q s k f} (h : code q = .pop k f) :
      StackStep code q s (f (s k).head?) (Function.update s k (s k).tail)
  | goto {q s q'} (h : code q = .goto q') : StackStep code q s q' s

/-- A deterministic sequence of exactly the given number of stack instructions. -/
inductive StackRuns (code : StackCode K Q) : ℕ → Q → Stacks K → Q → Stacks K → Prop
  | nil (q s) : StackRuns code 0 q s q s
  | cons {q s q' s' t u n} :
      StackStep code q s q' s' → StackRuns code n q' s' t u →
      StackRuns code (n + 1) q s t u

theorem StackRuns.trans {code : StackCode K Q} {a b q s q' s' t u}
    (h₁ : StackRuns code a q s q' s') (h₂ : StackRuns code b q' s' t u) :
    StackRuns code (a + b) q s t u := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hs _ ih => simpa [Nat.succ_add] using StackRuns.cons hs (ih h₂)

/-- Accepting leaf multiplicity up to a stack instruction bound. -/
def stackPaths (code : StackCode K Q) : ℕ → Q → Stacks K → ℕ
  | 0, _, _ => 0
  | n + 1, q, s =>
    match code q with
    | .push k b q' => stackPaths code n q' (Function.update s k (b :: s k))
    | .pop k f => stackPaths code n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto q' => stackPaths code n q' s
    | .choose low high => stackPaths code n low s + stackPaths code n high s
    | .halt b => b.toNat

/-- Every branch halts within the stated number of elementary instructions. -/
def StopsWithin (code : StackCode K Q) : ℕ → Q → Stacks K → Prop
  | 0, _, _ => False
  | n + 1, q, s =>
    match code q with
    | .push k b q' => StopsWithin code n q' (Function.update s k (b :: s k))
    | .pop k f => StopsWithin code n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto q' => StopsWithin code n q' s
    | .choose low high => StopsWithin code n low s ∧ StopsWithin code n high s
    | .halt _ => True

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRun
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

open UniversalMachine Turing

variable {Q : Type*}

/-- An exact finite run of deterministic two-tape commands between named configurations. -/
inductive Runs (code : Control Q) :
    ℕ → Q → Tape Symbol → Tape Symbol → Q → Tape Symbol → Tape Symbol → Prop
  | nil (q t u) : Runs code 0 q t u q t u
  | cons {q t u q' a d b e n r x y}
      (h : code q t.head u.head = .one (.next q' a d b e))
      (tail : Runs code n q' (updateTape t a d) (updateTape u b e) r x y) :
      Runs code (n+1) q t u r x y

/-- A two-way tape specified by the cells to the left and at or to the right of the head. -/
abbrev cells := Tape.mk₂ (Γ := Symbol)

@[simp] theorem cells_head (l : List Symbol) (x : Symbol) (r : List Symbol) :
    (cells l (x :: r)).head = x := rfl

@[simp] theorem cells_head_nil (l : List Symbol) : (cells l []).head = 0 := rfl

@[simp] theorem update_stay (t : Tape Symbol) : updateTape t t.head 0 = t := Tape.write_self t

/-- The head points to the stack top and every cell on its left is blank. -/
abbrev tapeList (s : List Symbol) := cells [] s

theorem cells_blank_left (s : List Symbol) : cells [0] s = tapeList s :=
  congrArg (fun l => Tape.mk' l (ListBlank.mk s))
    (show ListBlank.mk [(0 : Symbol)] = ListBlank.mk [] from Quotient.sound (Or.inr ⟨1, rfl⟩))

@[simp] theorem pop_cell (a : Symbol) (s : List Symbol) :
    updateTape (tapeList (a :: s)) 0 2 = tapeList s := cells_blank_left s

@[simp] theorem replace_top (a x : Symbol) (s : List Symbol) :
    updateTape (tapeList (x :: s)) a 0 = tapeList (a :: s) := rfl

@[simp] theorem write_left (a x : Symbol) (s : List Symbol) :
    updateTape (tapeList (x :: s)) a 1 = tapeList (0 :: a :: s) := rfl

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackLift
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

/-- Relabel the stack and control references of an instruction, preserving its operation and
its halt verdict. -/
@[simp] def StackOp.rename (ports : K → L) (labels : Q → R) : StackOp K Q → StackOp L R
  | .push k b q => .push (ports k) b (labels q)
  | .pop k f => .pop (ports k) (labels ∘ f)
  | .goto q => .goto (labels q)
  | .choose a b => .choose (labels a) (labels b)
  | .halt b => .halt b

/-- A source `halt` can be a return boundary for the linked machine. -/
@[simp] def StackOp.returns : StackOp K Q → Bool
  | .halt _ => true
  | _ => false

/-- Replace the stacks at installed ports and retain the ambient values at all
other labels. The injection hypothesis is used in the restriction theorems. -/
noncomputable def installStacks (ports : K → L) (base : Stacks L) (small : Stacks K) : Stacks L :=
  fun l => open Classical in if h : ∃ k, ports k = l then small h.choose else base l

@[simp] theorem installStacks_at {ports : K → L} (hp : Function.Injective ports)
    (base : Stacks L) (small : Stacks K) (k : K) :
    installStacks ports base small (ports k) = small k := by
  unfold installStacks
  split
  · rename_i h
    rw [hp h.choose_spec]
  · rename_i h
    exact (h ⟨k, rfl⟩).elim

theorem installStacks_outside {ports : K → L} (base : Stacks L) (small : Stacks K) {l : L}
    (hl : ∀ k, ports k ≠ l) : installStacks ports base small l = base l := by
  simp [installStacks, not_exists.mpr hl]

theorem installStacks_update [DecidableEq K] [DecidableEq L] {ports : K → L}
    (hp : Function.Injective ports) (base : Stacks L) (small : Stacks K) (k : K) (v : List Bool) :
    Function.update (installStacks ports base small) (ports k) v =
      installStacks ports base (Function.update small k v) := by
  funext l
  by_cases hm : ∃ j, ports j = l
  · obtain ⟨j, rfl⟩ := hm
    by_cases hj : j = k
    · subst j
      simp [installStacks_at hp]
    · simp [Function.update_of_ne (fun h => hj (hp h)), Function.update_of_ne hj, installStacks_at hp]
  · have hl := not_exists.mp hm
    rw [Function.update_of_ne (Ne.symm (hl k)), installStacks_outside _ _ hl,
      installStacks_outside _ _ hl]

variable [DecidableEq K] [DecidableEq L]

/-- Lift one deterministic source instruction with exactly the same cost. -/
theorem StackStep.lift {src : StackCode K Q} {target : StackCode L R} {q s q' s'}
    (run : StackStep src q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackStep target (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  cases run with
  | push h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [installStacks_at hp, installStacks_update hp] using
      (StackStep.push (s := installStacks ports base s) he)
  | pop h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [Function.comp_apply, installStacks_at hp, installStacks_update hp] using
      (StackStep.pop (s := installStacks ports base s) he)
  | goto h => exact .goto ((hc _ (by simp [h])).trans (by simp [h]))

/-- Linking preserves each step and each ambient stack outside the routine.
No control equality is required at the final state if it returns. -/
theorem StackRuns.lift {src : StackCode K Q} {target : StackCode L R} {n q s q' s'}
    (run : StackRuns src n q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackRuns target n (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  induction run with
  | nil => exact .nil ..
  | cons hs _ ih => exact .cons (hs.lift ports hp labels base hc) ih

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStacks
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A control label is local to this routine. `none` in an instruction's continuation
returns to the caller, while a halt ends the entire execution. -/
structure Routine (K Q : Type*) where
  /-- The local control label at which an invocation of the routine begins. -/
  entry : Q
  /-- The stack instruction at each local control label, using an absent successor to return to
  the caller. -/
  code : Q → StackOp K (Option Q)

namespace Routine

variable {K Q R M : Type*}

/-- Closed executable with an arbitrary halt outcome at the normal-return boundary. -/
def close (r : Routine K Q) (outcome : Bool) : StackCode K (Option Q)
  | none => .halt outcome
  | some q => r.code q

/-- Closes a routine as a stack program by installing a rejecting halt at its normal-return
boundary. -/
abbrev standalone (r : Routine K Q) := r.close false

/-- A deterministic execution from the routine entry to normal return in exactly the indicated
number of instructions, with the specified initial and final stack banks. -/
abbrev Runs [DecidableEq K] (r : Routine K Q) (t : ℕ) (s out : Stacks K) :=
  StackRuns r.standalone t (some r.entry) s none out

/-- Install a routine's control into its caller, redirecting normal returns. -/
def install (r : Routine K Q) (label : Q → R) (resume : Option R) (q : Q) :
    StackOp K (Option R) :=
  (r.code q).rename id (Option.elim · resume (some ∘ label))

/-- Returns normally in one instruction, preserving the stack bank. -/
def ret : Routine K Unit := ⟨(), fun _ => .goto none⟩

/-- Pushes one bit onto the specified stack and returns normally. -/
def push (k : K) (b : Bool) : Routine K Unit := ⟨(), fun _ => .push k b none⟩

/-- Halts the whole execution with the specified acceptance bit. -/
def halt (accept : Bool) : Routine K Unit := ⟨(), fun _ => .halt accept⟩

/-- Run both routines, returning normally only when the second does. -/
def followedBy (a : Routine K Q) (b : Routine K R) : Routine K (Q ⊕ R) :=
  ⟨.inl a.entry, Sum.elim (a.install Sum.inl (some (.inr b.entry))) (b.install Sum.inr none)⟩

/-- Two branch slots count separately, even for routines with identical effects. -/
def choose (a : Routine K Q) (b : Routine K R) : Routine K (Unit ⊕ (Q ⊕ R)) where
  entry := .inl ()
  code
    | .inl _ => .choose (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry)))
    | .inr (.inl q) => a.install (Sum.inr ∘ Sum.inl) none q
    | .inr (.inr q) => b.install (Sum.inr ∘ Sum.inr) none q

/-- Pop one bit, dispatching separately on an empty stack, zero, and one. -/
def popCase (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R) :
    Routine K (Unit ⊕ (M ⊕ (Q ⊕ R))) where
  entry := .inl ()
  code
    | .inl _ => .pop k fun
        | none => some (.inr (.inl missing.entry))
        | some false => some (.inr (.inr (.inl low.entry)))
        | some true => some (.inr (.inr (.inr high.entry)))
    | .inr (.inl q) => missing.install (Sum.inr ∘ Sum.inl) none q
    | .inr (.inr (.inl q)) => low.install (Sum.inr ∘ Sum.inr ∘ Sum.inl) none q
    | .inr (.inr (.inr q)) => high.install (Sum.inr ∘ Sum.inr ∘ Sum.inr) none q

/-- An empty stack ends the loop. On a present bit, first run the selected body.
When it returns, `repeatOn` decides whether to continue or to finish the scan. -/
def popLoop (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R) :
    Routine K (Unit ⊕ (Q ⊕ R)) where
  entry := .inl ()
  code
    | .inl _ => .pop k fun
        | none => none
        | some false => some (.inr (.inl low.entry))
        | some true => some (.inr (.inr high.entry))
    | .inr (.inl q) => low.install (Sum.inr ∘ Sum.inl) (if repeatOn false then some (.inl ()) else none) q
    | .inr (.inr q) => high.install (Sum.inr ∘ Sum.inr) (if repeatOn true then some (.inl ()) else none) q

variable [DecidableEq K]

/-- At a normal return the continuation receives the exact remaining fuel and stacks. -/
def countFrom (r : Routine K Q) (continuation : ℕ → Stacks K → ℕ) :
    ℕ → Option Q → Stacks K → ℕ
  | t, none, s => continuation t s
  | 0, some _, _ => 0
  | t + 1, some q, s =>
    match r.code q with
    | .push k b next => r.countFrom continuation t next (Function.update s k (b :: s k))
    | .pop k next => r.countFrom continuation t (next (s k).head?) (Function.update s k (s k).tail)
    | .goto next => r.countFrom continuation t next s
    | .choose a b => r.countFrom continuation t a s + r.countFrom continuation t b s
    | .halt accept => accept.toNat

/-- Counts accepting branches from the routine entry within the fuel budget, using the
continuation’s count at each normal return. -/
abbrev count (r : Routine K Q) (continuation : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :=
  r.countFrom continuation t (some r.entry) s

@[simp] theorem countFrom_none (r : Routine K Q) (c : ℕ → Stacks K → ℕ) (t : ℕ) (s : Stacks K) :
    r.countFrom c t none s = c t s := by cases t <;> rfl

end Routine
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackLink
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

/-- A deterministic run transfers to its caller without changing its cost. -/
theorem Runs.link {inner : Routine K Q} {t : ℕ} {s out : Stacks K}
    (run : inner.Runs t s out) (outer : Routine K R) (label : Q → R) (resume : Option R)
    (h : ∀ q, outer.code (label q) = inner.install label resume q) :
    StackRuns outer.standalone t (some (label inner.entry)) s resume out := by
  let labels (q : Option Q) := q.elim resume (some ∘ label)
  have hc (q : Option Q) (hq : (inner.standalone q).returns = false) :
      outer.standalone (labels q) = (inner.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => exact h q
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  simpa only [labels, Option.elim_none, Option.elim_some, Function.comp_apply, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackCall
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q : Type*} [DecidableEq Q]

/-- Redirect transitions entering the normal completion state to the caller. -/
def ofCode (code : StackCode K Q) (entry done : Q) : Routine K Q where
  entry := entry
  code q := if q = done then .goto none else
    (code q).rename id (fun q' => if q' = done then none else some q')

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryField
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary.Field

/-- Ports for two field streams, the unary width and its temporary copy, and saved right-hand
bits. -/
inductive Port where
  | width | widthBack | left | right | saved
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Construct the field-scanner bank from the width, restoration, input, and saved-bit stacks. -/
def store (width widthBack left right saved : List Bool) : Stacks Port
  | .width => width
  | .widthBack => widthBack
  | .left => left
  | .right => right
  | .saved => saved

/-- Field-scanning control carrying a comparison accumulator through paired reads, bit saving,
and width restoration. -/
inductive State (F : Type*) where
  | tick (f : F)
  | readLeft (f : F)
  | readRight (f : F) (a : Bool)
  | save (f : F) (b : Bool)
  | mark (f : F)
  | rewindWidth (f : F)
  | restoreMark (f : F)
  | done (f : F)
  | reject
  deriving DecidableEq, Fintype

variable {F : Type*} (step : F → Bool → Bool → F)

/-- Consume one bit pair per width mark, apply the comparison update, save the right bit, and
restore the width for the next field. -/
def code : StackCode Port (State F)
  | .tick f => .pop .width fun x => x.elim (.rewindWidth f) fun _ => .readLeft f
  | .readLeft f => .pop .left fun x => x.elim .reject (.readRight f)
  | .readRight f a => .pop .right fun x => x.elim .reject fun b => .save (step f a b) b
  | .save f b => .push .saved b (.mark f)
  | .mark f => .push .widthBack true (.tick f)
  | .rewindWidth f => .pop .widthBack fun x => x.elim (.done f) fun _ => .restoreMark f
  | .restoreMark f => .push .width true (.rewindWidth f)
  | .done _ => .halt true
  | .reject => .halt false

/-- Apply the field comparison update to consecutive bit pairs until either list ends. -/
def fold : F → List Bool → List Bool → F
  | f, a :: xs, b :: ys => fold (step f a b) xs ys
  | f, _, _ => f

end RAMTape.Boundary.Field

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSignedControl
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTape

open VPVNP.RAMTape VPVNP.UniversalMachine Turing

variable {Q : Type*} [Fintype Q]

noncomputable def number (start : Q) : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q start)
    ⟨0, Fintype.card_pos_iff.mpr ⟨start⟩⟩)

/-- Encode a signed halt by writing the sign symbol without moving the work head. -/
noncomputable def signedInstruction (start : Q) (negative : Bool) :
    Command Q → Instruction (Fintype.card Q)
  | .halt b => { instruction start (.halt b) with secondSymbol := if negative then 2 else 0 }
  | cmd => instruction start cmd

noncomputable def encodeRow (start : Q) (neg : Bool) : Choices Q → Branches (Fintype.card Q)
  | .stop => .stop
  | .one a => .one (signedInstruction start neg a)
  | .two a b => .two (signedInstruction start neg a) (signedInstruction start neg b)

/-- Compile the full signed finite control into a literal two-tape program. -/
noncomputable abbrev table (start : Q) (code : Control Q) (neg : Q → Bool) : Program :=
  ⟨Fintype.card Q, List.ofFn fun i : Fin (Fintype.card Q * 9) =>
    let q := (number start).symm ⟨i.val / 9, by omega⟩
    encodeRow start (neg q) (code q ⟨i.val % 9 / 3, by omega⟩ ⟨i.val % 3, by omega⟩),
    List.length_ofFn⟩

theorem lookup_signed (start : Q) (code : Control Q) (neg : Q → Bool) (q : Q)
    (t u : Tape Symbol) : branches (table start code neg) (running start q t u) =
      encodeRow start (neg q) (code q t.head u.head) := by
  let j := (number start q).val * 9 + t.head.val * 3 + u.head.val
  have hq := (number start q).isLt
  have hx := t.head.isLt
  have hy := u.head.isLt
  have hj : j < Fintype.card Q * 9 := by dsimp [j]; omega
  have hs : (running start q t u).state.val = (number start q).val + 2 := rfl
  unfold branches
  rw [hs, Nat.add_sub_cancel]
  change ((table start code neg).rows[j]?).getD (Branches.stop) = _
  unfold table
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp only [Option.getD_some, List.getElem_ofFn]
  have h₁ : (⟨j / 9, by omega⟩ : Fin (Fintype.card Q)) = number start q :=
    Fin.ext (by dsimp [j]; omega)
  have h₂ : (⟨j % 9 / 3, by omega⟩ : Symbol) = t.head := Fin.ext (by dsimp [j]; omega)
  have h₃ : (⟨j % 3, by omega⟩ : Symbol) = u.head := Fin.ext (by dsimp [j]; omega)
  simp [h₁, h₂, h₃]

/-- Signed path count starting in a named state of the literal program. -/
noncomputable def value (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : ℤ :=
  signedPaths (table start code neg) ticks (running start q t u)

/-- Contribution of a terminal instruction with its sign. -/
def haltWeight (accept negative : Bool) : ℤ := if accept then if negative then -1 else 1 else 0

/-- Value after carrying out one signed control command. -/
noncomputable def after (start : Q) (code : Control Q) (neg : Q → Bool) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : Command Q → ℤ
  | .halt b => haltWeight b (neg q)
  | .next r x d y e => value start code neg ticks r (updateTape t x d) (updateTape u y e)

end TeamTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FPath

open VPVNP.UniversalMachine

variable (F : Type*) [Field F] [Fintype F]

/-- The fixed field code places a one in the numbered position of the element. -/
noncomputable def code (a : F) (i : Fin (Fintype.card F)) : Bool :=
  decide (i = Fintype.equivFin F a)

/-- Decode a valid field output, assigning zero to every malformed word. -/
noncomputable def decodeWord (bits : Fin (Fintype.card F) → Bool) : F := by
  classical
  exact if h : ∃ a, code F a = bits then h.choose else 0

/-- Read the field output only on an accepting halt. -/
noncomputable def output {e : ℕ} (c : Config e) : F :=
  if c.state.val = 1 then
    decodeWord F fun i => decide ((c.secondTape.right₀.nth i.val).val = 2)
  else 0

/-- Run a decoded literal program with exactly one padding bit per clock tick. -/
noncomputable def witness {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) : F :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => output F ((List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x)))

/-- The universal field-valued tensor, with addition in the output field. -/
noncomputable def U {n : ℕ} (x : Fin n → Bool) : F :=
  ∑ w, witness F x w

/-- Recursive field sum over the leaves of the actual bounded binary path tree. -/
noncomputable def paths (p : Program) : ℕ → Config p.extra → F
  | 0, c => output F c
  | t + 1, c =>
    if c.state.val = 1 then output F c else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => paths p t (advance c a)
      | .two a b => paths p t (advance c a) + paths p t (advance c b)

end FPath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutputWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTape

open VPVNP.RAMTape VPVNP.UniversalMachine Turing
open TeamTape (lookup_signed encodeRow)

variable {Q F : Type*} [Fintype Q] [Fintype F] [Field F]

/-- Logical states and the field output writer's descending cell counter. -/
abbrev State (Q F : Type*) [Fintype F] := Q ⊕ (F × Fin (Fintype.card F))

noncomputable def mark (a : F) (i : ℕ) : Bool :=
  decide (i = (Fintype.equivFin F a).val)

noncomputable def symbol (a : F) (i : ℕ) : Symbol :=
  if mark a i then 2 else 0

def lastCell (F : Type*) [Fintype F] [Nonempty F] : Fin (Fintype.card F) :=
  ⟨Fintype.card F - 1, by have := Fintype.card_pos (α := F); omega⟩

def liftCommand (v : F) (x y : Symbol) : Command Q → Command (State Q F)
  | .halt true => .next (.inr (v, lastCell F)) x 0 y 0
  | .halt false => .halt false
  | .next r a d b e => .next (.inl r) a d b e

def liftChoices (v : F) (x y : Symbol) : Choices Q → Choices (State Q F)
  | .stop => .stop
  | .one a => .one (liftCommand v x y a)
  | .two a b => .two (liftCommand v x y a) (liftCommand v x y b)

noncomputable def writerRows (code : Control Q) (weight : Q → F) : Control (State Q F)
  | .inl q, x, y => liftChoices (weight q) x y (code q x y)
  | .inr (v,i), x, _ =>
    if i.val = 0 then .one (.halt true) else
      .one (.next (.inr (v, ⟨i.val - 1, by omega⟩)) x 0 (symbol v i.val) 1)

noncomputable def finalMark : State Q F → Bool
  | .inl _ => false
  | .inr (v,_) => mark v 0

/-- A literal program for a finite branching control with an arbitrary field weight on each
accepting instruction. Two occupied branch slots always count separately. -/
noncomputable abbrev machine (start : Q) (code : Control Q) (weight : Q → F) : Program :=
  TeamTape.table (.inl start) (writerRows code weight) finalMark

noncomputable def physical (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) : F :=
  FPath.paths F (machine start code weight) ticks (running (.inl start) q t u)

noncomputable def nextValue (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) : Command (State Q F) → F
  | .halt true => FPath.decodeWord F fun i =>
      decide (((u.write (if finalMark q then 2 else 0)).right₀.nth i.val).val = 2)
  | .halt false => 0
  | .next r a d b e => physical start code weight ticks r (updateTape t a d) (updateTape u b e)

/-- Field-valued path sum of the actual universal machine in a named original state. -/
noncomputable def value (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : F := physical start code weight ticks (.inl q) t u

/-- Continuation value of a logical command. A valid accepting halt returns its field weight. -/
noncomputable def after (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : Command Q → F
  | .halt b => if b then weight q else 0
  | .next r a d b e => value start code weight ticks r (updateTape t a d) (updateTape u b e)

end FieldTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackControl
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

/-- Control states used to scan to one stack and restore the packed tape. -/
inductive Phase (k : ℕ) (Q : Type*) where
  | ready (q : Q)
  | seek (q : Q) (remaining : Fin (k+1))
  | stash (q : Q) (remaining : Fin (k+1)) (value : Symbol)
  | tag (q : Q) (remaining : Fin (k+1))
  | pushing (q : Q) (bit : Bool)
  | restore (q : Q)
  | value (q : Q)
  | write (q : Q) (value : Symbol)
  deriving Fintype

variable {k : ℕ} {Q : Type*}

/-- Number of further stack separators to cross after reading this symbol. -/
def remaining (i : Fin (k+1)) (x : Symbol) : Fin (k+1) :=
  if x = 0 then ⟨i.val-1, by omega⟩ else i

/-- The physical two-tape instructions implementing the given stack table. -/
def rows (code : StackCode (Fin k) Q) : Control (Phase k Q)
  | .ready q, x, y =>
    match code q with
    | .push i .. | .pop i .. => .one (.next (.seek q i.castSucc) x 0 y 0)
    | .goto q' => .one (.next (.ready q') x 0 y 0)
    | .choose low high => .two (.next (.ready low) x 0 y 0) (.next (.ready high) x 0 y 0)
    | .halt b => .one (.halt b)
  | .seek q i, x, y =>
    if i.val = 0 then match code q with
      | .push _ b q' => .one (.next (.pushing q' b) x 1 y 0)
      | .pop _ f => if x = 0 then .one (.next (.restore (f none)) x 0 y 0)
        else .one (.next (.restore (f (some (x = 2)))) 0 2 y 0)
      | _ => .stop
    else .one (.next (.stash q (remaining i x) x) 0 2 y 1)
  | .stash q i x, a, _ => .one (.next (.tag q i) a 0 x 1)
  | .tag q i, x, _ => .one (.next (.seek q i) x 0 2 0)
  | .pushing q b, _, y => .one (.next (.restore q) (bit b) 0 y 0)
  | .restore q, x, y => if y = 0 then .one (.next (.ready q) x 0 y 0)
      else .one (.next (.value q) x 0 0 2)
  | .value q, x, y => .one (.next (.write q y) x 1 0 2)
  | .write q x, _, y => .one (.next (.restore q) x 0 y 0)

/-- Store the nearest saved symbol first. -/
def scratch (saved : List Symbol) : List Symbol :=
  saved.flatMap fun x => [2, x]

variable (code : StackCode (Fin k) Q)

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeStackAccess
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

/-- The primary tape's complete representation of a finite stack bank. -/
def packed (s : Stacks (Fin k)) := fields (List.ofFn s)

/-- Stack fields before the selected ordinal in the packed bank. -/
def before (s : Stacks (Fin k)) (i : Fin k) := (List.ofFn s).take i.val
/-- Stack fields after the selected ordinal in the packed bank. -/
def later (s : Stacks (Fin k)) (i : Fin k) := (List.ofFn s).drop (i.val+1)

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Input, working counters, and the four extracted data fields. Each stack
contains individual bits in head-first order. -/
inductive InputPort where
  | input | tmp | count | prefix | address | header | incident | addressCount | incidentCount | size
  deriving DecidableEq

instance : Fintype InputPort := derive_fintype% _

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputLength
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- States of the length pass that saves every input bit, counts it with a unary mark, and
restores the input. -/
inductive LengthPhase where
  | scan
  | save (bit : Bool)
  | mark
  | restore
  | put (bit : Bool)
  | done
  deriving DecidableEq, Fintype

/-- A fixed control, independent of the length and contents of the physical input. -/
def lengthCode : StackCode InputPort LengthPhase
  | .scan => .pop .input (fun b ↦ b.elim .restore .save)
  | .save b => .push .tmp b .mark
  | .mark => .push .size true .scan
  | .restore => .pop .tmp (fun b ↦ b.elim .done .put)
  | .put b => .push .input b .restore
  | .done => .halt true

def lengthStore (base : Stacks InputPort) (input tmp size : List Bool) : Stacks InputPort
  | .input => input
  | .tmp => tmp
  | .size => size
  | k => base k

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputPrefix
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Control for reading the unary prefix length, zero delimiter, and the indicated payload
bits, then restoring the whole prefix in order. -/
inductive PrefixPhase
  | entry | saveDigit | countDigit | delimiter | nextBit | readBit | saveBit (bit : Bool)
  | restore | put (bit : Bool) | done | reject
  deriving DecidableEq, Fintype

/-- Length-independent stack instructions for the first field. A missing
delimiter or a truncated table sends control to rejection. -/
def prefixCode : StackCode InputPort PrefixPhase
  | .entry => .pop .input fun b => b.elim .reject fun digit => if digit then .saveDigit else .delimiter
  | .saveDigit => .push .tmp true .countDigit
  | .countDigit => .push .count true .entry
  | .delimiter => .push .tmp false .nextBit
  | .nextBit => .pop .count fun marker => marker.elim .restore fun _ => .readBit
  | .readBit => .pop .input fun b => b.elim .reject .saveBit
  | .saveBit bit => .push .tmp bit .nextBit
  | .restore => .pop .tmp fun b => b.elim .done .put
  | .put bit => .push .prefix bit .restore
  | .done => .halt true
  | .reject => .halt false

def workStacks (base : Stacks InputPort) (bits tmp count result : List Bool) : Stacks InputPort
  | .input => bits
  | .tmp => tmp
  | .count => count
  | .prefix => result
  | k => base k

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeCeilLog
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

/-- Stack labels for the unary length, its rounded half, and accumulated address-width marks. -/
inductive Port where
  | src | tmp | out
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control of the repeated ceiling-halving rounds, with a finite counter for the fixed output
marks per nontrivial round. -/
inductive Phase (B : ℕ) where
  | scan | second | firstHalf
  | pair | save | skip
  | emit (marks : Fin (B+1))
  | transfer | put | done
  deriving DecidableEq, Fintype

/-- Each nontrivial round emits the fixed `B` bits. The changing count is
stored in unary on the stacks. -/
def code (B : ℕ) : StackCode Port (Phase B)
  | .scan => .pop .src fun b ↦ b.elim .done (fun _ ↦ .second)
  | .second => .pop .src fun b ↦ b.elim .done (fun _ ↦ .firstHalf)
  | .firstHalf => .push .tmp true .pair
  | .pair => .pop .src fun b ↦ b.elim (.emit (Fin.last B)) (fun _ ↦ .save)
  | .save => .push .tmp true .skip
  | .skip => .pop .src fun b ↦ b.elim (.emit (Fin.last B)) (fun _ ↦ .pair)
  | .emit i => if h : i.val = 0 then .goto .transfer
    else .push .out true (.emit ⟨i.val - 1, by have := i.isLt; omega⟩)
  | .transfer => .pop .tmp fun b ↦ b.elim .scan (fun _ ↦ .put)
  | .put => .push .src true .transfer
  | .done => .halt true

/-- Place the supplied bit lists on the length, intermediate, and width-output stacks. -/
def store (src tmp out : List Bool) : Stacks Port
  | .src => src
  | .tmp => tmp
  | .out => out

abbrev ones (n : ℕ) := List.replicate n true

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogControl
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

/-- Stack labels for a private write-log lookup, including the address, result, three log
streams, and five restoration stacks. -/
inductive Port where
  | query | out | keys | values | occupied | keySave | valueSave | querySave | countSave | resultSave
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Contents of the lookup stacks, with parallel streams for addresses, written values, and
entry marks. -/
structure Bank where
  /-- Bits of the query address. Its length determines how many bits to read per log word. -/
  q : List Bool
  /-- Output stack onto which the lookup restores the selected value. -/
  o : List Bool
  /-- Address words of the private write log in newest-first order. -/
  ks : List Bool
  /-- Written values in the same entry order as the address stream. -/
  vs : List Bool
  /-- One occupancy mark per log entry, including entries with zero-width words. -/
  marks : List Bool
  /-- Address bits saved in reverse order during the lookup. -/
  sk : List Bool
  /-- Written-value bits saved for restoration after the scan. -/
  sv : List Bool
  /-- Query bits temporarily removed while comparing an address. -/
  sq : List Bool
  /-- Occupancy marks removed from entries already visited. -/
  sm : List Bool
  /-- Bits of the selected value staged for transfer to the output. -/
  so : List Bool

/-- Select the bit stack of a lookup bank by its port. -/
def Bank.stacks (s : Bank) : Stacks Port
  | .query => s.q
  | .out => s.o
  | .keys => s.ks
  | .values => s.vs
  | .occupied => s.marks
  | .keySave => s.sk
  | .valueSave => s.sv
  | .querySave => s.sq
  | .countSave => s.sm
  | .resultSave => s.so

/-- Replace the bit stack at one lookup port. -/
def Bank.set (s : Bank) (p : Port) (x : List Bool) : Bank :=
  match p with
  | .query => {s with q := x}
  | .out => {s with o := x}
  | .keys => {s with ks := x}
  | .values => {s with vs := x}
  | .occupied => {s with marks := x}
  | .keySave => {s with sk := x}
  | .valueSave => {s with sv := x}
  | .querySave => {s with sq := x}
  | .countSave => {s with sm := x}
  | .resultSave => {s with so := x}

@[simp] theorem Bank.update_stacks (s : Bank) (p : Port) (x : List Bool) :
    Function.update s.stacks p x = (s.set p x).stacks := by
  funext k
  cases p <;> cases k <;> rfl

variable {w : ℕ}

/-- Store every key in increasing order of bit significance. -/
def keys (log : WriteLog w) : List Bool := log.flatMap fun e => wordBits e.1

/-- Concatenate the bit encodings of the written values in log order. -/
def values (log : WriteLog w) : List Bool := log.flatMap fun e => wordBits e.2

/-- Initialize lookup with the query, output tail, encoded write log, one mark per entry, and
empty restoration stacks. -/
def bank (a : Word w) (out : List Bool) (log : WriteLog w) : Bank :=
  ⟨wordBits a, out, keys log, values log, List.replicate log.length true, [], [], [], [], []⟩

/-- The common rewind loop specializes to each saved stream. -/
inductive Rewind where
  | query | keys | values | marks | result
  deriving DecidableEq

instance : Fintype Rewind := derive_fintype% _

/-- Finite lookup control for comparing keys, selecting a value or zero, and restoring the
scanned stacks. -/
inductive State where
  | record | saveMark
  | key (eq : Bool) | saveQ (eq b : Bool) | getK (eq b : Bool) | saveK (eq bit : Bool)
  | value (hit : Bool) | putQ (hit b : Bool) | getV (hit : Bool) | saveV (hit bit : Bool)
  | copyV (bit : Bool)
  | zero | saveZeroQ (bit : Bool) | emitZero
  | rewind (phase : Rewind) | put (phase : Rewind) (bit : Bool)
  | done | reject
  deriving DecidableEq, Fintype

/-- Scratch port holding the reversed bits for the current restoration pass. -/
def Rewind.src : Rewind → Port
  | .query => .querySave | .keys => .keySave | .values => .valueSave
  | .marks => .countSave | .result => .resultSave

/-- Port that receives the bits restored in the current pass. -/
def Rewind.dst : Rewind → Port
  | .query => .query | .keys => .keys | .values => .values
  | .marks => .occupied | .result => .out

/-- Advance through restoration of the query, keys, values, occupancy marks, and result, then
finish. -/
def Rewind.next : Rewind → State
  | .query => .rewind .keys | .keys => .rewind .values | .values => .rewind .marks
  | .marks => .rewind .result | .result => .done

/-- A load stops at the first matching full word. The key and value scans
both have width determined by the query, independently of its numeric value. -/
def loadCode : StackCode Port State
  | .record => .pop .occupied fun | none => .zero | some true => .saveMark | some false => .reject
  | .saveMark => .push .countSave true (.key true)
  | .key eq => .pop .query fun | none => .value eq | some b => .saveQ eq b
  | .saveQ eq b => .push .querySave b (.getK eq b)
  | .getK eq b => .pop .keys fun | none => .reject | some d => .saveK (eq && (b == d)) d
  | .saveK eq d => .push .keySave d (.key eq)
  | .value hit => .pop .querySave fun
    | none => if hit then .rewind .keys else .record
    | some b => .putQ hit b
  | .putQ hit b => .push .query b (.getV hit)
  | .getV hit => .pop .values fun | none => .reject | some v => .saveV hit v
  | .saveV hit v => .push .valueSave v (if hit then .copyV v else .value false)
  | .copyV v => .push .resultSave v (.value true)
  | .zero => .pop .query fun | none => .rewind .query | some b => .saveZeroQ b
  | .saveZeroQ b => .push .querySave b .emitZero
  | .emitZero => .push .resultSave false .zero
  | .rewind phase => .pop phase.src fun | none => phase.next | some b => .put phase b
  | .put phase b => .push phase.dst b (.rewind phase)
  | .done => .halt true
  | .reject => .halt false

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackRuns
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R M : Type*} [DecidableEq K]

theorem Runs.followedBy {a : Routine K Q} {b : Routine K R} {n m : ℕ} {s u out : Stacks K}
    (ha : a.Runs n s u) (hb : b.Runs m u out) : (a.followedBy b).Runs (n + m) s out :=
  (ha.link (a.followedBy b) Sum.inl (some (.inr b.entry)) (fun _ => rfl)).trans
    (hb.link (a.followedBy b) Sum.inr none (fun _ => rfl))

theorem runs_ret (s : Stacks K) : (ret : Routine K Unit).Runs 1 s s :=
  .cons (.goto rfl) (.nil ..)

theorem runs_push (k : K) (b : Bool) (s : Stacks K) :
    (push k b).Runs 1 s (Function.update s k (b :: s k)) :=
  .cons (.push rfl) (.nil ..)

variable (k : K) (missing : Routine K M) (low : Routine K Q) (high : Routine K R)
    {s out : Stacks K} {t : ℕ}

theorem runs_popCase_empty (hs : s k = []) (hm : missing.Runs t s out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hm.link r (Sum.inr ∘ Sum.inl) none (fun _ => rfl)
  have hup : Function.update s k [] = s := by rw [← hs, Function.update_eq_self]
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inl missing.entry))) s := by
    simpa only [hs, List.head?_nil, List.tail_nil, hup] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

theorem runs_popCase_false {tail : List Bool} (hs : s k = false :: tail)
    (hl : low.Runs t (Function.update s k tail) out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hl.link r (Sum.inr ∘ Sum.inr ∘ Sum.inl) none (fun _ => rfl)
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inr (.inl low.entry))))
      (Function.update s k tail) := by
    simpa only [hs, List.head?_cons, List.tail_cons] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

theorem runs_popCase_true {tail : List Bool} (hs : s k = true :: tail)
    (hh : high.Runs t (Function.update s k tail) out) :
    (popCase k missing low high).Runs (t + 1) s out := by
  let r := popCase k missing low high
  have h := hh.link r (Sum.inr ∘ Sum.inr ∘ Sum.inr) none (fun _ => rfl)
  have he : StackStep r.standalone (some r.entry) s (some (.inr (.inr (.inr high.entry))))
      (Function.update s k tail) := by
    simpa only [hs, List.head?_cons, List.tail_cons] using
      (StackStep.pop (code := r.standalone) (s := s) (q := some r.entry)
        (show r.standalone (some r.entry) = .pop k _ from rfl))
  exact .cons he h

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A finite control packaged with its entry, so separately typed opcode
routines can form a single fixed program by sequencing. -/
structure FiniteRoutine (K : Type) where
  /-- Finite control-state type of the returning stack routine. -/
  State : Type
  [finiteState : Fintype State]
  /-- Stack routine on the specified ports and finite control states. -/
  body : Routine K State

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

/-- Package a returning stack routine with its finite control-state type. -/
def ofRoutine [Fintype Q] (r : Routine K Q) : FiniteRoutine K := ⟨Q, r⟩

/-- Sequence two finite routines so the return from the first enters the second. -/
def followedBy (a b : FiniteRoutine K) : FiniteRoutine K := ofRoutine (a.body.followedBy b.body)

/-- The finite routine that immediately returns. -/
def ret : FiniteRoutine K := ofRoutine Routine.ret

/-- Execution of the routine from the input bank to the output bank in the given number of
steps. -/
abbrev Runs [DecidableEq K] (a : FiniteRoutine K) (n : ℕ) (s t : Stacks K) := a.body.Runs n s t

theorem Runs.followedBy [DecidableEq K] {a b : FiniteRoutine K} {m n : ℕ} {s t u : Stacks K}
    (ha : a.Runs m s t) (hb : b.Runs n t u) : (a.followedBy b).Runs (m + n) s u :=
  Routine.Runs.followedBy ha hb

/-- Redirect the normal halts of a finite subprogram into the caller. Rejection
remains a rejecting halt. No extra step is charged for a normal return. -/
def ofStackCode [Fintype Q] (src : StackCode K Q) (ports : K → L) (entry : Q)
    (normal : Q → Bool) : FiniteRoutine L := ofRoutine {
  entry := entry
  code := fun q => if normal q then .goto none else
    (src q).rename ports (fun j => if normal j then none else some j) }

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

/-- Architectural, public, persistent, scratch, and private write-log stack labels for a fixed
instruction table. -/
inductive Port (r k : ℕ) where
  | reg (i : Fin r) | pub (i : Fin k) | persistent | work (i : Fin 16) | logPort (i : AddressLog.Port)
  deriving DecidableEq, Fintype

variable {r k w p : ℕ}

/-- Encode a private write log by its keys, values, and occupancy marks, with the other log
ports empty. -/
def logStacks (log : WriteLog w) : Stacks AddressLog.Port
  | .keys => AddressLog.keys log
  | .values => AddressLog.values log
  | .occupied => List.replicate log.length true
  | _ => []

/-- Between instructions, every work stack and address-log scratch stack is
empty. The architectural bank is independent of the program-counter label. -/
def bank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    Stacks (Port r k)
  | .reg i => wordBits (reg i)
  | .pub i => wordBits (pub i)
  | .persistent => wordBits persistent
  | .work _ => []
  | .logPort i => logStacks log i

/-- Encode the public words, persistent state, registers, and writes of a RAM configuration as
a stack bank. -/
def configBank (pub : Fin k → Word w) (c : LogConfig w p r) := bank pub c.persistent c.reg c.writes

end ISA
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRoutinePorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q : Type}

/-- Run an existing routine at the caller's physical port names. The control
states, including the normal return, are copied verbatim. -/
def FiniteRoutine.onPorts (r : FiniteRoutine K) (ports : K → L) : FiniteRoutine L :=
  .ofRoutine ⟨r.body.entry, fun q => (r.body.code q).rename ports id⟩

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackLoop
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine.Runs

variable {K Q R : Type*} [DecidableEq K]
variable (k : K) (repeatOn : Bool → Bool) (low : Routine K Q) (high : Routine K R)
variable {s mid out : Stacks K} {tail : List Bool} {n m : ℕ}

def nextState (bit : Option Bool) : Option (Unit ⊕ (Q ⊕ R)) :=
  match bit with
  | none => none
  | some false => some (.inr (.inl low.entry))
  | some true => some (.inr (.inr high.entry))

theorem enter :
    StackStep (popLoop k repeatOn low high).standalone
      (some (popLoop k repeatOn low high).entry) s (nextState low high (s k).head?)
      (Function.update s k (s k).tail) :=
  StackStep.pop rfl

/-- The terminating empty pop preserves the stacks. -/
theorem popLoop_empty (hstack : s k = []) :
    (popLoop k repeatOn low high).Runs 1 s s := by
  have hs := enter k repeatOn low high (s := s)
  rw [hstack] at hs
  have hup : Function.update s k ([] : List Bool) = s := by
    rw [← hstack]
    exact Function.update_eq_self k s
  change StackStep _ _ s none (Function.update s k []) at hs
  rw [hup] at hs
  exact .cons hs (.nil ..)

theorem popLoop_body {b : Bool} (hstack : s k = b :: tail)
    (hbody : if b then high.Runs n (Function.update s k tail) mid
      else low.Runs n (Function.update s k tail) mid) :
    StackRuns (popLoop k repeatOn low high).standalone (n + 1)
      (some (popLoop k repeatOn low high).entry) s
      (if repeatOn b then some (popLoop k repeatOn low high).entry else none) mid := by
  have hs := enter k repeatOn low high (s := s)
  rw [hstack] at hs
  cases b with
  | false =>
    have hb : low.Runs n (Function.update s k tail) mid := hbody
    exact .cons hs (hb.link _ (Sum.inr ∘ Sum.inl) _ (fun _ => rfl))
  | true =>
    have hb : high.Runs n (Function.update s k tail) mid := hbody
    exact .cons hs (hb.link _ (Sum.inr ∘ Sum.inr) _ (fun _ => rfl))

/-- A continuing iteration costs one pop plus the body and the remaining loop. -/
theorem popLoop_continue {b : Bool} (hstack : s k = b :: tail) (hrep : repeatOn b = true)
    (hbody : if b then high.Runs n (Function.update s k tail) mid
      else low.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out := by
  have h := popLoop_body k repeatOn low high hstack hbody
  rw [ite_eq_left hrep] at h
  simpa only [Nat.add_comm n 1] using h.trans hrest

theorem popLoop_true_continue (hstack : s k = true :: tail) (hrep : repeatOn true = true)
    (hbody : high.Runs n (Function.update s k tail) mid)
    (hrest : (popLoop k repeatOn low high).Runs m mid out) :
    (popLoop k repeatOn low high).Runs (1 + n + m) s out :=
  popLoop_continue k repeatOn low high hstack hrep hbody hrest

end RAMTape.Routine.Runs

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.SliceArithmeticCallClear
section

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceArithmetic.CallClear

open RAMTape

variable {K : Type} [DecidableEq K]

/-- Discard the bits on one port and return on the first empty pop. -/
def clear (k : K) : FiniteRoutine K := FiniteRoutine.ofRoutine {
  entry := ()
  code := fun _ => .pop k fun b => b.map fun _ => () }

/-- A fixed table of ports to erase before a normal return. -/
def cleanup : List K → FiniteRoutine K
  | [] => .ret
  | i :: is => (clear i).followedBy (cleanup is)

/-- Stack bank obtained by emptying the specified ports and retaining all other contents. -/
def erased (ks : List K) (s : Stacks K) : Stacks K :=
  fun k => if k ∈ ks then [] else s k

end SliceArithmetic.CallClear

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TallyStacks
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

/-- A natural-number value for each tally register. -/
abbrev State (K : Type*) := K → ℕ

variable {K Q : Type*} [DecidableEq K]

/-- Represents each unary register by a stack containing one true bit per unit of its value. -/
def encode (s : State K) : Stacks K := fun k => List.replicate (s k) true

theorem encode_update (s : State K) (k : K) (v : ℕ) :
    Function.update (encode s) k (List.replicate v true) = encode (Function.update s k v) := by
  funext j
  by_cases hj : j = k <;> simp [encode, hj]

theorem increment (s : State K) (k : K) :
    (Routine.push k true).Runs 1 (encode s) (encode (Function.update s k (s k + 1))) := by
  rw [← encode_update, List.replicate_succ]
  exact Routine.runs_push k true _

/-- Loop from a unary count `n` to zero. A body runs once per mark, with its
actual cost and state allowed to vary between iterations. -/
theorem drainRuns (src : K) (body : Routine K Q) (states : ℕ → State K) (cost : ℕ → ℕ)
    (n : ℕ) (hs : ∀ i ≤ n, states i src = i)
    (hb : ∀ i < n, body.Runs (cost i) (encode (Function.update (states (i + 1)) src i))
      (encode (states i))) :
    (Routine.popLoop src (fun _ => true) body body).Runs
      (1 + ∑ i ∈ Finset.range n, (1 + cost i)) (encode (states n)) (encode (states 0)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    exact Routine.Runs.popLoop_empty src (fun _ => true) body body (by simp [encode, hs])
  | succ n ih =>
    have rest := ih (fun i hi => hs i (by omega)) (fun i hi => hb i (by omega))
    have head : encode (states (n+1)) src = true :: List.replicate n true := by
      simp [encode, hs (n+1) le_rfl, List.replicate_succ]
    have one := hb n (Nat.lt_succ_self n)
    rw [← encode_update] at one
    simpa only [Finset.sum_range_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Routine.Runs.popLoop_true_continue src (fun _ => true) body body head rfl one rest

/-- Transfers marks from a source stack to a distinct destination until the source is empty,
adding its tally to the destination. -/
abbrev move (src dst : K) :=
  Routine.popLoop src (fun _ => true) (Routine.push dst true) (Routine.push dst true)

theorem move_runs (src dst : K) (hne : src ≠ dst) (s : State K) :
    (move src dst).Runs (2 * s src + 1) (encode s)
      (encode (Function.update (Function.update s src 0) dst (s dst + s src))) := by
  let f (j : ℕ) := Function.update (Function.update s src j) dst (s dst + (s src - j))
  have h := drainRuns src (Routine.push dst true) f (fun _ => 1) (s src)
    (fun i _ => by simp [f, Function.update_of_ne hne]) (by
      intro i hi
      have hi' : s src - (i+1) + 1 = s src-i := by omega
      have hstate : Function.update (Function.update (f (i+1)) src i) dst
          (Function.update (f (i+1)) src i dst + 1) = f i := by
        ext a
        by_cases he : a = dst
        · subst a
          simp [f, Function.update_of_ne hne.symm, ← hi', Nat.add_assoc]
        · by_cases ha : a = src <;> simp [f, ha, he, hne]
      rw [← hstate]
      exact increment _ _)
  have hf : f (s src) = s := by simp [f, Function.update_eq_self]
  simpa [move, hf, f, Nat.mul_comm, Nat.add_comm] using h

abbrev scatter (src a b : K) :=
  let body := (Routine.push a true).followedBy (Routine.push b true)
  Routine.popLoop src (fun _ => true) body body

theorem scatter_runs (src a b : K) (hsa : src ≠ a) (hsb : src ≠ b) (hab : a ≠ b)
    (s : State K) : (scatter src a b).Runs (3*s src+1) (encode s)
    (encode (Function.update (Function.update (Function.update s src 0) a (s a+s src)) b (s b+s src))) := by
  let f (j : ℕ) := Function.update (Function.update (Function.update s src j)
    a (s a + (s src - j))) b (s b + (s src - j))
  let body := (Routine.push a true).followedBy (Routine.push b true)
  have h := drainRuns src body f (fun _ => 2) (s src)
    (fun i _ => by simp [f, hsa, hsb]) (by
      intro i hi
      let pre := Function.update (f (i+1)) src i
      let mid := Function.update pre a (pre a + 1)
      have step := (increment pre a).followedBy (increment mid b)
      have hstate : Function.update mid b (mid b + 1) = f i := by
        have hi' : s src - (i+1) + 1 = s src - i := by omega
        ext z
        by_cases hz : z = b
        · subst z
          simp [f, mid, pre, hab.symm, hsb.symm, ← hi', Nat.add_assoc]
        · by_cases ha : z = a
          · subst z
            simp [f, mid, pre, hz, hsa.symm, ← hi', Nat.add_assoc]
          · by_cases hs : z = src <;> simp [f, mid, pre, hz, ha, hs, hsa, hsb]
      rw [← hstate]
      exact step)
  have hf : f (s src) = s := by simp [f, Function.update_eq_self]
  simpa [scatter, body, hf, f, Nat.mul_comm, Nat.add_comm] using h

/-- Preserve the source while adding its contents to the destination. -/
abbrev copyAdd (src dst tmp : K) := (move src tmp).followedBy (scatter tmp src dst)

theorem copyAdd_runs (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : State K) (ht : s tmp = 0) : (copyAdd src dst tmp).Runs (5*s src+2)
      (encode s) (encode (Function.update s dst (s dst+s src))) := by
  let m := Function.update (Function.update s src 0) tmp (s tmp + s src)
  have first := move_runs src tmp hst s
  have second := scatter_runs tmp src dst hst.symm hdt.symm hsd m
  have hfinal : Function.update (Function.update (Function.update m tmp 0) src (m src+m tmp)) dst
      (m dst+m tmp) = Function.update s dst (s dst+s src) := by
    ext a
    by_cases ha : a = dst
    · subst a
      simp [m, ht, hdt, hsd.symm]
    · by_cases h₁ : a = src
      · subst a
        simp [m, ht, ha, hst]
      · by_cases h₂ : a = tmp <;> simp [m, ht, ha, h₁, h₂, hst.symm, hdt.symm]
  rw [hfinal] at second
  have hcost : 2*s src+1 + (3*m tmp+1) = 5*s src+2 := by simp [m, ht]; omega
  rw [← hcost]
  exact first.followedBy second

end RAMTape.Tally

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputParametersMultiply
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

open Routine

variable {K : Type*}

/-- Add the product of the two input tallies to `dst`. -/
def mulAdd (lhs rhs dst outer tmp : K) :=
  let body := (Routine.push lhs true).followedBy (copyAdd rhs dst tmp)
  (move lhs outer).followedBy (Routine.popLoop outer (fun _ => true) body body)

variable [DecidableEq K]

/-- Frame for the three stacks that change during the outer loop. -/
def mulFrame (s : State K) (lhs dst outer : K) (a d n : ℕ) : State K :=
  fun i => if i = lhs then a else if i = dst then d else if i = outer then n else s i

theorem mulAdd_runs (lhs rhs dst outer tmp : K) (hd : [lhs, rhs, dst, outer, tmp].Nodup)
    (s : State K) (ho : s outer = 0) (ht : s tmp = 0) :
    (mulAdd lhs rhs dst outer tmp).Runs (s lhs * (5 * s rhs + 6) + 2)
      (encode s) (encode (Function.update s dst (s dst + s lhs * s rhs))) := by
  simp [List.nodup_cons] at hd
  obtain ⟨⟨hlr, hld, hlo, hlt⟩, ⟨hrd, hro, hrt⟩, ⟨hdo, hdt⟩, hot⟩ := hd
  let frame := mulFrame s lhs dst outer
  have setL (a d n v : ℕ) : Function.update (frame a d n) lhs v = frame v d n := by
    funext i
    by_cases h : i = lhs <;> simp [frame, mulFrame, h]
  have setD (a d n v : ℕ) : Function.update (frame a d n) dst v = frame a v n := by
    funext i
    by_cases h : i = dst <;> simp [frame, mulFrame, h, Ne.symm hld]
  have setO (a d n v : ℕ) : Function.update (frame a d n) outer v = frame a d v := by
    funext i
    by_cases h : i = outer <;> simp [frame, mulFrame, h, Ne.symm hlo, Ne.symm hdo]
  let states (i : ℕ) := frame (s lhs - i) (s dst + (s lhs - i) * s rhs) i
  let body := (Routine.push lhs true).followedBy (copyAdd rhs dst tmp)
  have hstates (i : ℕ) (_ : i ≤ s lhs) : states i outer = i := by
    simp [states, frame, mulFrame, Ne.symm hlo, Ne.symm hdo]
  have hbody (i : ℕ) (hi : i < s lhs) :
      body.Runs (1 + (5 * s rhs + 2)) (encode (Function.update (states (i+1)) outer i))
        (encode (states i)) := by
    let a := s lhs - (i + 1)
    let d := s dst + a * s rhs
    have hpop : Function.update (states (i+1)) outer i = frame a d i := setO _ _ _ _
    have hsucc : a + 1 = s lhs - i := by dsimp [a]; omega
    have hpush := increment (frame a d i) lhs
    have hval : (frame a d i) lhs = a := by simp [frame, mulFrame]
    rw [hval, setL] at hpush
    have htmp : (frame (a+1) d i) tmp = 0 := by
      simp [frame, mulFrame, Ne.symm hlt, Ne.symm hdt, Ne.symm hot, ht]
    have hcopy := copyAdd_runs rhs dst tmp hrd hrt hdt (frame (a+1) d i) htmp
    have hright : (frame (a+1) d i) rhs = s rhs := by
      simp [frame, mulFrame, Ne.symm hlr, hrd, hro]
    have hdst : (frame (a+1) d i) dst = d := by simp [frame, mulFrame, Ne.symm hld]
    rw [hright, hdst, setD] at hcopy
    have hout : frame (a+1) (d + s rhs) i = states i := by
      unfold states
      rw [← hsucc, Nat.succ_mul]
      simp [d, Nat.add_assoc]
    rw [hpop, ← hout]
    exact hpush.followedBy hcopy
  have hloop := drainRuns outer body states (fun _ => 1 + (5 * s rhs + 2)) (s lhs) hstates hbody
  have hmove := move_runs lhs outer hlo s
  have hstart : Function.update (Function.update s lhs 0) outer (s outer + s lhs) = states (s lhs) := by
    funext i
    by_cases he : i = lhs <;> by_cases he' : i = outer <;>
      simp_all [states, frame, mulFrame, Ne.symm hdo, Ne.symm hlo]
  have hend : states 0 = Function.update s dst (s dst + s lhs * s rhs) := by
    funext i
    by_cases he : i = dst <;> by_cases he' : i = lhs <;> by_cases he'' : i = outer <;>
      simp_all [states, frame, mulFrame, Ne.symm hdo, Ne.symm hlo, Ne.symm hld]
  rw [hstart] at hmove
  rw [hend] at hloop
  have h := hmove.followedBy hloop
  convert! h using 1
  simp
  ring

end RAMTape.Tally

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePrivateISABank
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- A bank in which the query and output log ports are occupied. -/
def stagedBank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) : Stacks (Port r k)
  | .logPort .query => query
  | .logPort .out => out
  | port => bank pub persistent reg log port

@[simp] theorem stagedBank_empty (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) : stagedBank pub s reg log [] [] = bank pub s reg log := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogPhases
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

def Rewind.pair (ph : Rewind) (s : Bank) (x y : List Bool) : Bank :=
  (s.set ph.src x).set ph.dst y

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogStore
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

/-- States for saving the new address and value, restoring their input stacks, and prepending
the write to the log. -/
inductive StoreState where
  | readKey | readValue (k : Bool) | saveKey (k v : Bool) | saveValue (v : Bool)
  | restore | popValue (k : Bool) | restoreKey (k v : Bool) | restoreValue (k v : Bool)
  | pushKey (k v : Bool) | pushValue (v : Bool) | mark | done | reject
  deriving DecidableEq, Fintype

/-- Stack instructions that prepend the address and value to the log and push an occupancy
mark, including for zero-width words. -/
def storeCode : StackCode Port StoreState
  | .readKey => .pop .query fun | none => .restore | some k => .readValue k
  | .readValue k => .pop .out fun | none => .reject | some v => .saveKey k v
  | .saveKey k v => .push .keySave k (.saveValue v)
  | .saveValue v => .push .valueSave v .readKey
  | .restore => .pop .keySave fun | none => .mark | some k => .popValue k
  | .popValue k => .pop .valueSave fun | none => .reject | some v => .restoreKey k v
  | .restoreKey k v => .push .query k (.restoreValue k v)
  | .restoreValue k v => .push .out v (.pushKey k v)
  | .pushKey k v => .push .keys k (.pushValue v)
  | .pushValue v => .push .values v .restore
  | .mark => .push .occupied true .done
  | .done => .halt true
  | .reject => .halt false

abbrev StoreRun (n : ℕ) (q : StoreState) (s : Bank) (q' : StoreState) (t : Bank) :=
  StackRuns storeCode n q s.stacks q' t.stacks

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open Routine

/-- Fixed-width fields following the prefix on a site tape, namely the address, four-bit
header, and incident vector. -/
inductive Field where
  | address | header | incident
  deriving DecidableEq

/-- Select the unary width counter for the address, header, or incident vector. -/
def Field.counter : Field → InputPort
  | .address => .addressCount
  | .header => .count
  | .incident => .incidentCount

/-- Select the stack on which the reader deposits the requested field. -/
def Field.output : Field → InputPort
  | .address => .address
  | .header => .header
  | .incident => .incident

def copyBit :=
  popCase InputPort.input (Routine.halt false) (Routine.push .tmp false) (Routine.push .tmp true)

/-- Consume one input bit per true width mark, pushing the bits onto a temporary stack in
reverse order. -/
def collect (f : Field) :=
  popLoop f.counter (fun _ => true) (Routine.halt false) copyBit

/-- Move the collected field bits from the temporary stack to their output stack in original
order. -/
def restore (f : Field) :=
  popLoop .tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true)

/-- Read one fixed-width field by collecting its bits and then restoring their order. -/
def readField (f : Field) := (collect f).followedBy (restore f)

/-- The unrelated registers are carried through all field instructions. -/
def frame (s : Stacks InputPort) (f : Field) (input count tmp output : List Bool) :
    Stacks InputPort := fun j =>
  if j = .input then input else if j = f.counter then count else
    if j = .tmp then tmp else if j = f.output then output else s j

/-- Deterministic stack update after a field has been read. -/
def fieldResult (s : Stacks InputPort) (f : Field) (data suffix : List Bool) : Stacks InputPort :=
  Function.update (Function.update (Function.update s .input suffix) f.counter []) f.output (data ++ s f.output)

/-- A zero padding bit consumes a pop and a return. A one in this region
executes a rejecting halt. -/
def padding := popLoop InputPort.input (fun _ => true) Routine.ret (Routine.halt false)

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TallyConstantRoutines
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

variable {K : Type*} [DecidableEq K]

/-- The finite control itself specifies the literal number of marks to append. -/
def addConstant (k : K) (a : ℕ) : Routine K (Fin (a+1)) where
  entry := Fin.last a
  code i := if h : i.val = 0 then .goto none else
    .push k true (some ⟨i.val - 1, by have := i.isLt; omega⟩)

theorem addConstant_runs (k : K) (a : ℕ) (s : State K) :
    (addConstant k a).Runs (a+1) (encode s) (encode (Function.update s k (s k+a))) := by
  have aux (j : ℕ) (hj : j ≤ a) (u : State K) :
      StackRuns (addConstant k a).standalone (j+1) (some ⟨j, by omega⟩) (encode u)
        none (encode (Function.update u k (u k+j))) := by
    induction j generalizing u with
    | zero =>
      simp only [Nat.add_zero, Function.update_eq_self]
      exact .cons (.goto rfl) (.nil ..)
    | succ j ih =>
      let v := Function.update u k (u k+1)
      have later := ih (by omega) v
      have hstate : Function.update v k (v k+j) = Function.update u k (u k+(j+1)) := by
        simp only [v, Function.update_self, Function.update_idem]
        congr 1
        omega
      rw [hstate] at later
      have step : StackStep (addConstant k a).standalone (some ⟨j+1, by omega⟩)
          (encode u) (some ⟨j, by omega⟩) (encode v) := by
        rw [show encode v = Function.update (encode u) k (true :: encode u k) from by
          rw [← encode_update, List.replicate_succ]; rfl]
        exact .push (by simp [Routine.standalone, Routine.close, addConstant])
      exact .cons step later
  exact aux a le_rfl s

/-- Pop all marks, returning on the first empty pop. -/
abbrev clear (k : K) := Routine.popLoop k (fun _ => true) (Routine.ret : Routine K Unit) Routine.ret

theorem clear_runs (k : K) (s : State K) :
    (clear k).Runs (2*s k+1) (encode s) (encode (Function.update s k 0)) := by
  have h := drainRuns k Routine.ret (fun j => Function.update s k j) (fun _ => 1) (s k)
    (fun _ _ => by simp) (fun i _ => by
      simp only [Function.update_idem]
      exact Routine.runs_ret _)
  simpa [clear, Function.update_eq_self, Nat.mul_comm, Nat.add_comm] using h

end RAMTape.Tally

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordScan
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape

/-- The two operand stacks, reversed temporary result and final output stack for a binary word
scan. -/
inductive ScanPort where
  | left | right | tmp | out
  deriving DecidableEq

instance : Fintype ScanPort := derive_fintype% _

/-- Control for reading paired operand bits, carrying the Boolean flag, emitting a temporary
result and reversing it onto the output. -/
inductive ScanState where
  | left (flag : Bool)
  | right (flag bit : Bool)
  | emit (out flag : Bool)
  | restore (flag : Bool)
  | put (flag bit : Bool)
  | done (flag : Bool)
  | reject
  deriving DecidableEq, Fintype

/-- Run the one-bit operation on corresponding bits and return the result in word order with
the final flag in control. -/
def scanCode (step : Bool → Bool → Bool → Bool × Bool) : StackCode ScanPort ScanState
  | .left c => .pop .left (fun | none => .restore c | some b => .right c b)
  | .right c b => .pop .right (fun | none => .reject | some d => .emit (step c b d).1 (step c b d).2)
  | .emit bit c => .push .tmp bit (.left c)
  | .restore c => .pop .tmp (fun | none => .done c | some b => .put c b)
  | .put c bit => .push .out bit (.restore c)
  | .done _ => .halt true
  | .reject => .halt false

/-- Install the supplied bit lists on the left, right, temporary and output ports of the scan. -/
def scanStacks (x y tmp out : List Bool) : Stacks ScanPort
  | .left => x
  | .right => y
  | .tmp => tmp
  | .out => out

theorem write_left (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .left l = scanStacks l y t o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

theorem write_right (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .right l = scanStacks x l t o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

theorem write_tmp (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .tmp l = scanStacks x y l o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

theorem write_out (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .out l = scanStacks x y t l := by
  funext k; cases k <;> simp [Function.update, scanStacks]

theorem scan_first (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (x y t o : List Bool) (hlen : x.length = y.length) :
    StackRuns (scanCode step) (3 * x.length + 1) (.left c) (scanStacks x y t o)
      (.restore (scan step c x y).2) (scanStacks [] [] ((scan step c x y).1.reverse ++ t) o) := by
  induction x generalizing c y t with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp hlen.symm
    subst y
    have hp : StackStep (scanCode step) (.left c) (scanStacks [] [] t o)
        (.restore c) (scanStacks [] [] t o) := by
      simpa [write_left, scanStacks] using (StackStep.pop (s := scanStacks [] [] t o)
        (show scanCode step (.left c) = _ from rfl))
    exact .cons hp (.nil ..)
  | cons b xs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ys =>
      have hleft : StackStep (scanCode step) (.left c) (scanStacks (b :: xs) (d :: ys) t o)
          (.right c b) (scanStacks xs (d :: ys) t o) := by
        simpa [write_left, scanStacks] using (StackStep.pop (s := scanStacks (b :: xs) (d :: ys) t o)
          (show scanCode step (.left c) = _ from rfl))
      have hright : StackStep (scanCode step) (.right c b) (scanStacks xs (d :: ys) t o)
          (.emit (step c b d).1 (step c b d).2) (scanStacks xs ys t o) := by
        simpa [write_right, scanStacks] using (StackStep.pop (s := scanStacks xs (d :: ys) t o)
          (show scanCode step (.right c b) = _ from rfl))
      have hemit : StackStep (scanCode step) (.emit (step c b d).1 (step c b d).2) (scanStacks xs ys t o)
          (.left (step c b d).2) (scanStacks xs ys ((step c b d).1 :: t) o) := by
        simpa [write_tmp, scanStacks] using (StackStep.push (s := scanStacks xs ys t o)
          (show scanCode step (.emit (step c b d).1 (step c b d).2) = _ from rfl))
      simpa only [scan, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons, Nat.mul_succ, Nat.add_assoc] using
          StackRuns.cons hleft (.cons hright (.cons hemit (ih _ _ _ (Nat.succ.inj hlen))))

theorem scan_restore (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (t o : List Bool) :
    StackRuns (scanCode step) (2 * t.length + 1) (.restore c) (scanStacks [] [] t o)
      (.done c) (scanStacks [] [] [] (t.reverse ++ o)) := by
  induction t generalizing o with
  | nil =>
    have hpop : StackStep (scanCode step) (.restore c) (scanStacks [] [] [] o)
        (.done c) (scanStacks [] [] [] o) := by
      simpa [write_tmp, scanStacks] using (StackStep.pop (s := scanStacks [] [] [] o)
        (show scanCode step (.restore c) = _ from rfl))
    exact .cons hpop (.nil ..)
  | cons b t ih =>
    have hpop : StackStep (scanCode step) (.restore c) (scanStacks [] [] (b :: t) o)
        (.put c b) (scanStacks [] [] t o) := by
      simpa [write_tmp, scanStacks] using (StackStep.pop (s := scanStacks [] [] (b :: t) o)
        (show scanCode step (.restore c) = _ from rfl))
    have hpush : StackStep (scanCode step) (.put c b) (scanStacks [] [] t o)
        (.restore c) (scanStacks [] [] t (b :: o)) := by
      simpa [write_out, scanStacks] using (StackStep.push (s := scanStacks [] [] t o)
        (show scanCode step (.put c b) = _ from rfl))
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, Nat.mul_succ, Nat.add_assoc] using StackRuns.cons hpop (.cons hpush (ih _))

/-- Both inputs are consumed. The output stack receives the little-endian
result. The scratch stack is empty and the final flag is retained. -/
theorem scanRuns (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (x y o : List Bool) (hlen : x.length = y.length) :
    StackRuns (scanCode step) (5 * x.length + 2) (.left c) (scanStacks x y [] o)
      (.done (scan step c x y).2) (scanStacks [] [] [] ((scan step c x y).1 ++ o)) := by
  have hf := scan_first step c x y [] o hlen
  simp only [List.append_nil] at hf
  have hr := scan_restore step (scan step c x y).2 (scan step c x y).1.reverse o
  simp only [List.reverse_reverse, List.length_reverse, length_scan step c x y hlen] at hr
  convert hf.trans hr using 1
  omega

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordOperands
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Operand

open RAMTape BurstRAM

/-- Control for clearing the destination, scanning a source word with a finite bit
transformation, and restoring the source. -/
inductive State (A : Type*)
  | clear (a : A) | read (a : A) | save (b out : Bool) (a : A) | emit (out : Bool) (a : A)
  | restore (a : A) | takeOut (b : Bool) (a : A) | putSrc (b out : Bool) (a : A)
  | putOut (out : Bool) (a : A) | done (a : A) | reject
  deriving DecidableEq, Fintype

variable {A : Type*}

/-- Load an operand word using the given bit transition, overwrite the destination and restore
the source in its original order. -/
def code (step : A → Bool → Bool × A) : StackCode ScanPort (State A)
  | .clear a => .pop .out fun b => b.elim (.read a) fun _ => .clear a
  | .read a => .pop .left fun b => b.elim (.restore a) fun x => .save x (step a x).1 (step a x).2
  | .save b out a => .push .right b (.emit out a)
  | .emit out a => .push .tmp out (.read a)
  | .restore a => .pop .right fun b => b.elim (.done a) fun x => .takeOut x a
  | .takeOut b a => .pop .tmp fun d => d.elim .reject fun x => .putSrc b x a
  | .putSrc b out a => .push .left b (.putOut out a)
  | .putOut out a => .push .out out (.restore a)
  | .done _ => .halt true
  | .reject => .halt false

/-- Output bit list and final finite state obtained by applying the operand transformation once
per input bit. -/
def emitted (step : A → Bool → Bool × A) : A → List Bool → List Bool × A
  | a, [] => ([], a)
  | a, b :: xs =>
    let (out, next) := step a b
    let (rest, final) := emitted step next xs
    (out :: rest, final)

/-- Load any saved word from a register, the persistent input, or public data. -/
def copyBit (_ : Unit) (b : Bool) : Bool × Unit := (b, ())

/-- A fixed literal is compiled into a finite family of control states for
its successively halved values. Word width affects only the input stack. -/
def literalBit (k : ℕ) (a : Fin (k + 1)) (_ : Bool) : Bool × Fin (k + 1) :=
  (decide (a.val % 2 = 1), ⟨a.val / 2, (Nat.div_le_self _ _).trans_lt a.isLt⟩)

end TapeWord.Operand

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordSimple
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- RAM operations computable by scanning pairs of corresponding bits with a single Boolean
carry or borrow. -/
inductive ScanOp where
  | add | sub | bitAnd | bitOr | bitXor
  deriving DecidableEq

/-- Identify the bit-scan operation with the corresponding binary RAM opcode. -/
def ScanOp.opcode : ScanOp → BinaryOp
  | .add => .add
  | .sub => .sub
  | .bitAnd => .bitAnd
  | .bitOr => .bitOr
  | .bitXor => .bitXor

/-- Compute one output bit and the next carry or borrow. Bitwise logical operations compute the
output without a carry. -/
def ScanOp.step : ScanOp → Bool → Bool → Bool → Bool × Bool
  | .add => addBit
  | .sub => subBit
  | .bitAnd => fun _ a b => (a && b, false)
  | .bitOr => fun _ a b => (a || b, false)
  | .bitXor => fun _ a b => (a ^^ b, false)

theorem addScan_wordBits {w : ℕ} (a b : Word w) :
    (addScan false (wordBits a) (wordBits b)).1 = wordBits (a + b) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_addScan (c := false) hlen
  simp only [length_wordBits] at hr
  have hv := addScan_spec (c := false) hlen
  simp only [length_wordBits, value_wordBits, Bool.toNat_false, Nat.add_zero] at hv
  have hlo := value_lt (addScan false (wordBits a) (wordBits b)).1
  rw [hr] at hlo
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_add, ← hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

theorem subScan_wordBits {w : ℕ} (a b : Word w) :
    (subScan false (wordBits a) (wordBits b)).1 = wordBits (a - b) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_subScan (c := false) hlen
  simp only [length_wordBits] at hr
  have hv := subScan_spec (c := false) hlen
  simp only [length_wordBits, value_wordBits, Bool.toNat_false, Nat.add_zero] at hv
  have hlo := value_lt (subScan false (wordBits a) (wordBits b)).1
  rw [hr] at hlo
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_sub]
  have hb := b.isLt
  cases h : (subScan false (wordBits a) (wordBits b)).2
  · simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hv
    have he : 2^w - b.val + a.val = value (subScan false (wordBits a) (wordBits b)).1 + 2^w := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hlo]
  · simp only [h, Bool.toNat_true, Nat.mul_one] at hv
    have he : 2^w - b.val + a.val = value (subScan false (wordBits a) (wordBits b)).1 := by omega
    rw [he, Nat.mod_eq_of_lt hlo]

theorem logic_wordBits {w : ℕ} (op : Bool → Bool → Bool) (hzero : op false false = false)
    (a b : Word w) : (logicScan op (wordBits a) (wordBits b)).1 =
      wordBits (Fin.ofNat (2^w) (Nat.bitwise op a.val b.val)) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_scan (fun _ x y => (op x y, false)) false _ _ hlen
  have hs := logicScan_spec hzero hlen
  have hlo := value_lt (logicScan op (wordBits a) (wordBits b)).1
  change (logicScan op (wordBits a) (wordBits b)).1.length = _ at hr
  rw [hr, length_wordBits] at hlo
  simp only [value_wordBits] at hs
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_ofNat, ← hs, Nat.mod_eq_of_lt hlo]

theorem ScanOp.result_wordBits {w : ℕ} (op : ScanOp) (a b : Word w) :
    (scan op.step false (wordBits a) (wordBits b)).1 = wordBits (op.opcode.eval a b) := by
  cases op with
  | add => exact addScan_wordBits ..
  | sub => exact subScan_wordBits ..
  | bitAnd => exact logic_wordBits (· && ·) rfl a b
  | bitOr => exact logic_wordBits (· || ·) rfl a b
  | bitXor => exact logic_wordBits (· ^^ ·) rfl a b

/-- Literal bit-stack executions of all five linear-time binary opcodes. -/
theorem ScanOp.word_run {w : ℕ} (op : ScanOp) (a b : Word w) :
    StackRuns (scanCode op.step) (5 * w + 2) (.left false) (scanStacks (wordBits a) (wordBits b) [] [])
      (.done (scan op.step false (wordBits a) (wordBits b)).2)
      (scanStacks [] [] [] (wordBits (op.opcode.eval a b))) := by
  simpa only [length_wordBits, op.result_wordBits, List.append_nil] using
    scanRuns op.step false (wordBits a) (wordBits b) [] (by simp)

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackTotal
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Routine

variable {K Q R : Type*} [DecidableEq K]

/-- Every branch from the given local control halts or returns within the available fuel, with
each normal return satisfying the continuation at its remaining fuel and final stack bank. -/
def AllStopsFrom (r : Routine K Q) (cont : ℕ → Stacks K → Prop) :
    ℕ → Option Q → Stacks K → Prop
  | t, none, s => cont t s
  | 0, some _, _ => False
  | t+1, some q, s =>
    match r.code q with
    | .push k b next => r.AllStopsFrom cont t next (Function.update s k (b :: s k))
    | .pop k next => r.AllStopsFrom cont t (next (s k).head?) (Function.update s k (s k).tail)
    | .goto next => r.AllStopsFrom cont t next s
    | .choose a b => r.AllStopsFrom cont t a s ∧ r.AllStopsFrom cont t b s
    | .halt _ => True

/-- The all-branches termination condition for a routine started at its entry label, with the
continuation checked on each normal return. -/
abbrev AllStops (r : Routine K Q) (cont : ℕ → Stacks K → Prop) (n : ℕ) (s : Stacks K) :=
  r.AllStopsFrom cont n (some r.entry) s

@[simp] theorem allStopsFrom_none (r : Routine K Q) (c : ℕ → Stacks K → Prop)
    (t : ℕ) (s : Stacks K) : r.AllStopsFrom c t none s ↔ c t s := by cases t <;> rfl

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PrimedCounterBits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open BurstRAM ParseGrammar

variable {n m s w : ℕ}

/-- Canonical little-endian representation of an in-range natural. -/
def digits (w k : ℕ) : List Bool := wordBits (Fin.ofNat (2^w) k)

end PrimedCounter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordShiftControl
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

/-- Stacks for the remaining shift amount, data word, reversed temporary data, output and
scratch bits. -/
inductive Reg
  | amount | data | temp | output | scratch
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.amount, .data, .temp, .output, .scratch}, fun k => by cases k <;> simp⟩

/-- Control for the bounded shift loop, decrementing the amount, inserting zeros, and reversing
data when implementing a left shift. -/
inductive State
  | start | prepare | putPrepare (b : Bool)
  | loop | borrow (b : Bool) | borrowFalse (b : Bool) | borrowOne
  | restore | putTrue | clear (b : Bool) | zero (b : Bool) | consume | discard
  | reverseData | putTemp (b : Bool) | restoreData | putOut (b : Bool)
  | finish | reverseOut | putFinal (b : Bool) | done
  deriving DecidableEq, Fintype

/-- Fixed control that discards at most one data bit per successful decrement and preserves the
word width by filling vacated positions with zeros. -/
def code (left : Bool) : StackCode Reg State
  | .start => .goto (if left then .prepare else .loop)
  | .prepare => .pop .temp fun b => b.elim .loop .putPrepare
  | .putPrepare b => .push .data b .prepare
  | .loop => .pop .data fun b => b.elim .discard .borrow
  | .borrow b => .pop .amount fun a => a.elim (.clear b) fun v =>
      if v then .borrowOne else .borrowFalse b
  | .borrowFalse b => .push .scratch true (.borrow b)
  | .borrowOne => .push .amount false .restore
  | .restore => .pop .scratch fun t => t.elim .consume (fun _ => .putTrue)
  | .putTrue => .push .amount true .restore
  | .clear b => .pop .scratch fun t => t.elim (.zero b) (fun _ => .clear b)
  | .zero b => .push .data b .reverseData
  | .consume => .push .output false .loop
  | .discard => .pop .amount fun a => a.elim .finish (fun _ => .discard)
  | .reverseData => .pop .data fun b => b.elim .restoreData .putTemp
  | .putTemp b => .push .temp b .reverseData
  | .restoreData => .pop .temp fun b => b.elim .finish .putOut
  | .putOut b => .push .output b .restoreData
  | .finish => .goto (if left then .reverseOut else .done)
  | .reverseOut => .pop .output fun b => b.elim .done .putFinal
  | .putFinal b => .push .temp b .reverseOut
  | .done => .halt true

/-- Place the five supplied lists on the shift amount, data, temporary, output and scratch
ports. -/
def store (amount data temp output scratch : List Bool) : Stacks Reg
  | .amount => amount
  | .data => data
  | .temp => temp
  | .output => output
  | .scratch => scratch

theorem update_store (a d t o s bits : List Bool) (k : Reg) :
    Function.update (store a d t o s) k bits = match k with
      | .amount => store bits d t o s
      | .data => store a bits t o s
      | .temp => store a d bits o s
      | .output => store a d t bits s
      | .scratch => store a d t o bits := by
  funext i
  cases k <;> cases i <;> simp [store]

end TapeWord.Shift

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordShiftBorrow
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

theorem clear_run (left b : Bool) (d t o s : List Bool) :
    StackRuns (code left) (s.length + 1) (.clear b) (store [] d t o s)
      (.zero b) (store [] d t o []) := by
  induction s with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true]); exact .nil ..
  | cons x s ih =>
    simp only [List.length_cons]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
    exact ih

theorem restore_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * s.length + 1) .restore (store a d t o s)
      .consume (store (List.replicate s.length true ++ a) d t o []) := by
  induction s generalizing a with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true]); exact .nil ..
  | cons x s ih =>
    simp only [List.length_cons, Nat.mul_succ, List.replicate_succ', List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
    exact ih (true :: a)

theorem borrow_pending (left b : Bool) (a d t o s : List Bool) :
    ∃ k ≤ 4 * a.length + 2 * s.length + 3,
      if value a = 0 then
        StackRuns (code left) k (.borrow b) (store a d t o s) (.zero b) (store [] d t o [])
      else ∃ a', a'.length = a.length ∧ value a' = value a - 1 ∧
        StackRuns (code left) k (.borrow b) (store a d t o s) .consume
          (store (List.replicate s.length true ++ a') d t o []) := by
  induction a generalizing s with
  | nil =>
    refine ⟨s.length + 1 + 1, by simp only [List.length_nil]; omega, ?_⟩
    simp only [value, ite_true]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
    exact clear_run left b d t o s
  | cons x a ih =>
    cases x with
    | true =>
      refine ⟨2 * s.length + 1 + 1 + 1, by simp only [List.length_cons]; omega, ?_⟩
      have hn : value (true :: a) ≠ 0 := by simp [value]
      simp only [hn, ↓reduceIte]
      refine ⟨false :: a, rfl, by simp [value], ?_⟩
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
      exact restore_run left (false :: a) d t o s
    | false =>
      obtain ⟨k, hk, run⟩ := ih (true :: s)
      refine ⟨k + 1 + 1, by simp only [List.length_cons] at *; omega, ?_⟩
      by_cases hz : value a = 0
      · have hz' : value (false :: a) = 0 := by simp [value, hz]
        simp only [hz', ↓reduceIte]
        simp only [hz, ↓reduceIte] at run
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
        exact run
      · have hn : value (false :: a) ≠ 0 := by simp [value, hz]
        simp only [hn, ↓reduceIte]
        simp only [hz, ↓reduceIte] at run
        obtain ⟨a', hlen, hval, hr⟩ := run
        refine ⟨true :: a', by simp [hlen], ?_, ?_⟩
        · simp only [value, Bool.toNat_true, Bool.toNat_false]
          omega
        · ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
          ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])
          simpa only [List.length_cons, List.replicate_succ', List.append_assoc,
          List.singleton_append] using hr

/-- A positive binary shift amount decreases by one with its width preserved.
For a zero amount, the zero branch is reached with both amount and scratch empty. -/
theorem borrow_run (left b : Bool) (a d t o : List Bool) :
    ∃ k ≤ 5 * (a.length + 1) + 5,
      if value a = 0 then
        StackRuns (code left) k (.borrow b) (store a d t o []) (.zero b) (store [] d t o [])
      else ∃ a', a'.length = a.length ∧ value a' = value a - 1 ∧
        StackRuns (code left) k (.borrow b) (store a d t o []) .consume (store a' d t o []) := by
  obtain ⟨k, hk, run⟩ := borrow_pending left b a d t o []
  exact ⟨k, by simp only [List.length_nil] at hk; omega, by simpa using run⟩

end TapeWord.Shift

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordShiftMove
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

theorem prepare_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * t.length + 1) .prepare (store a d t o s)
      .loop (store a (t.reverse ++ d) [] o s) := by
  (induction t generalizing d with | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil .. | cons b xs ih => simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact ih (b :: d))

theorem reverseData_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * d.length + 1) .reverseData (store a d t o s)
      .restoreData (store a [] (d.reverse ++ t) o s) := by
  (induction d generalizing t with | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil .. | cons b xs ih => simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact ih (b :: t))

theorem restoreData_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * t.length + 1) .restoreData (store a d t o s)
      .finish (store a d [] (t.reverse ++ o) s) := by
  (induction t generalizing o with | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil .. | cons b xs ih => simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact ih (b :: o))

theorem reverseOut_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * o.length + 1) .reverseOut (store a d t o s)
      .done (store a d (o.reverse ++ t) [] s) := by
  (induction o generalizing t with | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil .. | cons b xs ih => simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact ih (b :: t))

theorem discard_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (a.length + 1) .discard (store a d t o s)
      .finish (store [] d t o s) := by
  induction a with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b a ih =>
    simp only [List.length_cons]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih

end TapeWord.Shift

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordMul
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Mul

open RAMTape

/-- Bit stacks for the multiplier, multiplicand, running accumulator and temporary shifted and
summed words. -/
inductive Reg
  | multiplier | multiplicand | accumulator | shifted | sum
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.multiplier, .multiplicand, .accumulator, .shifted, .sum},
    fun k => by cases k <;> simp⟩

/-- Control states for initialization and for the shift-and-add rounds that consume successive
multiplier bits. -/
inductive State
  | init | saveInit (bit : Bool) | zeroInit | restoreInit | pushInit (bit : Bool)
  | loop | scanX (use carry previous : Bool) | scanAcc (use carry previous x : Bool)
  | saveX (use next previous x out : Bool) | saveSum (use next x out : Bool)
  | reverseX | reverseSum (x : Bool) | putX (x a : Bool) | putSum (a : Bool)
  | discard | done | fail
  deriving DecidableEq, Fintype

/-- The only data in finite control are the handful of bits between pop and
push instructions. Inputs are copied into these stacks by the caller. -/
def code : StackCode Reg State
  | .init => .pop .multiplicand fun b => b.elim .restoreInit .saveInit
  | .saveInit b => .push .shifted b .zeroInit
  | .zeroInit => .push .accumulator false .init
  | .restoreInit => .pop .shifted fun b => b.elim .loop .pushInit
  | .pushInit b => .push .multiplicand b .restoreInit
  | .loop => .pop .multiplier fun b => b.elim .discard (fun use => .scanX use false false)
  | .scanX use carry previous =>
    .pop .multiplicand fun b => b.elim .reverseX (.scanAcc use carry previous)
  | .scanAcc use carry previous b => .pop .accumulator fun d =>
    d.elim .fail fun bit =>
      let step := addBit carry (use && b) bit
      .saveX use step.2 previous b step.1
  | .saveX use next previous b out => .push .shifted previous (.saveSum use next b out)
  | .saveSum use next b out => .push .sum out (.scanX use next b)
  | .reverseX => .pop .shifted fun b => b.elim .loop .reverseSum
  | .reverseSum b => .pop .sum fun a => a.elim .fail (.putX b)
  | .putX b a => .push .multiplicand b (.putSum a)
  | .putSum a => .push .accumulator a .reverseX
  | .discard => .pop .multiplicand fun b => b.elim .done (fun _ => .discard)
  | .done => .halt true
  | .fail => .halt false

/-- Install the five bit lists as the current multiplication operands, accumulator and
temporary words. -/
def store (bits x acc xr ar : List Bool) : Stacks Reg
  | .multiplier => bits
  | .multiplicand => x
  | .accumulator => acc
  | .shifted => xr
  | .sum => ar

theorem update_store (bits x acc xr ar word : List Bool) (k : Reg) :
    Function.update (store bits x acc xr ar) k word = match k with
      | .multiplier => store word x acc xr ar
      | .multiplicand => store bits word acc xr ar
      | .accumulator => store bits x word xr ar
      | .shifted => store bits x acc word ar
      | .sum => store bits x acc xr word := by
  funext i
  cases k <;> cases i <;> simp [store]

-- The instruction choice must reduce to a literal push or pop.

theorem scan_run (use carry prev : Bool) (bits x acc xr ar : List Bool)
    (hlen : acc.length = x.length) :
    StackRuns code (4 * x.length + 1) (.scanX use carry prev) (store bits x acc xr ar)
      .reverseX (store bits [] [] ((mulScan use carry prev x acc).1.reverse ++ xr)
        ((mulScan use carry prev x acc).2.reverse ++ ar)) := by
  induction x generalizing carry prev acc xr ar with
  | nil =>
    have he : acc = [] := List.length_eq_zero_iff.mp hlen
    subst acc
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact .nil ..
  | cons b x ih =>
    cases acc with
    | nil => simp at hlen
    | cons d acc =>
      have ht := ih (addBit carry (use && b) d).2 b acc (prev :: xr)
        ((addBit carry (use && b) d).1 :: ar) (Nat.succ.inj hlen)
      simp only [List.length_cons, Nat.mul_succ, mulScan, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      exact ht

theorem reverse_run (bits x acc xr ar : List Bool) (hlen : ar.length = xr.length) :
    StackRuns code (4 * xr.length + 1) .reverseX (store bits x acc xr ar)
      .loop (store bits (xr.reverse ++ x) (ar.reverse ++ acc) [] []) := by
  induction xr generalizing x acc ar with
  | nil =>
    have he : ar = [] := List.length_eq_zero_iff.mp hlen
    subst ar
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact .nil ..
  | cons b xr ih =>
    cases ar with
    | nil => simp at hlen
    | cons d ar =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      exact ih (b :: x) (d :: acc) ar (Nat.succ.inj hlen)

theorem discard_run (x acc : List Bool) :
    StackRuns code (x.length + 1) .discard (store [] x acc [] []) .done (store [] [] acc [] []) := by
  induction x with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b x ih => simp only [List.length_cons]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact ih

/-- Consume the multiplier and compute a multiply-add, with wraparound. -/
theorem loop_run (bits x acc : List Bool) (hlen : acc.length = x.length) :
    StackRuns code (bits.length * (8 * x.length + 3) + (x.length + 2))
      .loop (store bits x acc [] []) .done (store [] [] (mulFold bits x acc) [] []) := by
  induction bits generalizing x acc with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, mulFold]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact discard_run x acc
  | cons use bits ih =>
    let p := mulRound use x acc
    obtain ⟨hx, ha⟩ := length_mulRound use hlen
    have scan := scan_run use false false bits x acc [] [] hlen
    have rev := reverse_run bits [] [] p.1.reverse p.2.reverse (by simp [p, hx, ha])
    have h1 : StackRuns code (4 * x.length + 1) (.scanX use false false)
        (store bits x acc [] []) .reverseX (store bits [] [] p.1.reverse p.2.reverse) := by
      simpa [p, mulRound] using scan
    have h2 : StackRuns code (4 * x.length + 1) .reverseX
        (store bits [] [] p.1.reverse p.2.reverse) .loop (store bits p.1 p.2 [] []) := by
      simpa [p, hx] using rev
    have h3 := ih p.1 p.2 (ha.trans hx.symm)
    rw [show p.1.length = x.length from hx] at h3
    have htotal : (use :: bits).length * (8 * x.length + 3) + (x.length + 2) =
        ((4 * x.length + 1) + (4 * x.length + 1) +
        (bits.length * (8 * x.length + 3) + (x.length + 2))) + 1 := by
      simp only [List.length_cons]
      ring
    rw [htotal]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact (h1.trans h2).trans h3

theorem init_run (bits x acc xr : List Bool) :
    StackRuns code (3 * x.length + 1) .init (store bits x acc xr [])
      .restoreInit (store bits [] (List.replicate x.length false ++ acc) (x.reverse ++ xr) []) := by
  induction x generalizing acc xr with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.replicate_succ']
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih (false :: acc) (b :: xr)

theorem init_restore (bits x acc xr : List Bool) :
    StackRuns code (2 * xr.length + 1) .restoreInit (store bits x acc xr [])
      .loop (store bits (xr.reverse ++ x) acc [] []) := by
  induction xr generalizing x with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b xr ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih (b :: x)

/-- Start with two words and empty work stacks. The accumulator is initialized
to a zero word of the multiplicand's width. All four other stacks are empty at
exit. For equal widths `w` the time is `8*w² + 9*w + 4`. -/
theorem multiply_run (bits x : List Bool) :
    StackRuns code (bits.length * (8 * x.length + 3) + (6 * x.length + 4))
      .init (store bits x [] [] []) .done
      (store [] [] (mulFold bits x (List.replicate x.length false)) [] []) := by
  let acc := List.replicate x.length false
  have h1 := init_run bits x [] []
  have h2 := init_restore bits [] acc x.reverse
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2
  have h3 := loop_run bits x acc (by simp [acc])
  convert (h1.trans h2).trans h3 using 1
  ring

/-- The multiplication opcode, at every word width, is implemented by this
single finite control. Each input and output uses the RAM word bit encoding. -/
theorem multiply_word_run {w : ℕ} (a b : BurstRAM.Word w) :
    StackRuns code (8 * w ^ 2 + 9 * w + 4) .init
      (store (BurstRAM.wordBits b) (BurstRAM.wordBits a) [] [] []) .done
      (store [] [] (BurstRAM.wordBits (BurstRAM.PrivateRAM.BinaryOp.mul.eval a b)) [] []) := by
  have h := multiply_run (BurstRAM.wordBits b) (BurstRAM.wordBits a)
  simp only [BurstRAM.length_wordBits, mulFold_wordBits] at h
  rw [show 8 * w ^ 2 + 9 * w + 4 = w * (8 * w + 3) + (6 * w + 4) by ring]
  exact h

end TapeWord.Mul

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP.RAMTape VPVNP.BurstRAM

/-- Canonical live and halted forms of the successor link. -/
inductive Frame (w k : ℕ) where
  | live (pc : Word w) (registers : Fin k → Word w) (ticks : Word w)
  | accepted (ticks : Word w)

variable {w k : ℕ}

/-- The elapsed logical ticks are visible in either form. -/
def Frame.elapsed : Frame w k → Word w
  | .live _ _ t | .accepted t => t

/-- The status bit is true exactly for the propagated accepted halt. -/
def Frame.halted : Frame w k → Bool
  | .live .. => false
  | .accepted _ => true

/-- Fixed-width payload in the order program counter, registers, cumulative ticks.
At a halt the program counter and registers are zero and the cumulative clock is retained. -/
def Frame.words : Frame w k → List (Word w)
  | .live pc regs tick => pc :: List.ofFn regs ++ [tick]
  | .accepted tick => (0 : Word w) :: List.replicate k 0 ++ [tick]

/-- The actual shared binary link payload, least-significant bit first within a word. -/
def Frame.bits (f : Frame w k) : List Bool := f.halted :: f.words.flatMap wordBits

theorem wordData_length (xs : List (Word w)) : (xs.flatMap wordBits).length = xs.length*w := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, length_wordBits, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Each predecessor/successor link has exactly one tag bit and `k+2` complete words. -/
theorem Frame.bits_length (f : Frame w k) : f.bits.length = 1+(k+2)*w := by
  rw [Frame.bits, List.length_cons, wordData_length]
  cases f <;> simp only [Frame.words, List.length_cons, List.length_append, List.length_ofFn, List.length_nil, List.length_replicate] <;> ring

theorem eq_of_flatMap_words {xs ys : List (Word w)} (hlen : xs.length = ys.length)
    (h : xs.flatMap wordBits = ys.flatMap wordBits) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have he := List.append_inj h (show (wordBits x).length = (wordBits y).length by simp)
      rw [(List.ofFn_injective.comp (VPVNP.RAMSerialization.wordBits w).injective) he.1,
        ih (Nat.succ.inj hlen) he.2]

/-- Two checked ends of a physical link agree in status, PC, every register and time.
This includes zero-width words and an empty register file. -/
theorem Frame.bits_injective : Function.Injective (@Frame.bits w k) := by
  intro f g he
  have ht := (List.cons.inj he).1
  have hw := eq_of_flatMap_words (show f.words.length = g.words.length by cases f <;> cases g <;> simp [Frame.words])
    (List.cons.inj he).2
  cases f with
  | accepted t =>
    cases g with
    | live => contradiction
    | accepted u => simpa [Frame.words] using hw
  | live pc regs t =>
    cases g with
    | accepted => contradiction
    | live pc' regs' u =>
      have ⟨hp, he'⟩ := List.cons.inj hw
      have eqs := List.append_inj he' (by simp)
      obtain rfl := hp
      obtain rfl : regs = regs' := List.ofFn_injective eqs.1
      obtain rfl : t = u := List.cons.inj eqs.2 |>.1
      rfl

/-- The unique startup frame. No predecessor is needed at processor zero. -/
def initial (pc : Word w) (regs : Fin k → Word w) : Frame w k := .live pc regs 0

/-- Scan a locally prescribed outgoing frame and the guessed shared bits. Both
streams must end together and all compared bit positions must agree. -/
inductive CompareState where
  | left (agree : Bool) | right (bit : Option Bool) (agree : Bool) | done (agree : Bool)
  deriving Fintype

def afterPair (eq : Bool) : Option Bool → Option Bool → CompareState
  | none, b => .done (eq && b.isNone)
  | some _, none => .done false
  | some a, some b => .left (eq && (a == b))

/-- The left stream is on the false port and the physical link stream on the true port. -/
def compareCode : StackCode Bool CompareState
  | .left eq => .pop false (fun b => .right b eq)
  | .right bit eq => .pop true (afterPair eq bit)
  | .done eq => .halt eq

/-- The two physical bit stacks compared by the outgoing validator. -/
def streams (xs ys : List Bool) : Stacks Bool := fun b => if b then ys else xs

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorEnds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorEnds

open TapeWord BurstRAM

/-- States for scanning and restoring the site address while recording whether outgoing and
incoming edges exist. -/
inductive State where
  | read (outgoing incoming : Bool)
  | save (outgoing incoming bit : Bool)
  | restore (outgoing incoming : Bool)
  | put (outgoing incoming bit : Bool)
  | done (outgoing incoming : Bool)
  deriving DecidableEq, Fintype

variable {K : Type*}

/-- The control scans a site address once, then transfers its bits back. -/
def code (src tmp : K) : StackCode K State
  | .read o i => .pop src fun b => b.elim (.restore o i) fun x => .save (o || !x) (i || x) x
  | .save o i x => .push tmp x (.read o i)
  | .restore o i => .pop tmp fun b => b.elim (.done o i) (.put o i)
  | .put o i x => .push src x (.restore o i)
  | .done _ _ => .halt true

variable [DecidableEq K] (src tmp : K)

def bank (s : Stacks K) (x t : List Bool) : Stacks K :=
  Function.update (Function.update s tmp t) src x

end RAMTape.SuccessorEnds

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorTags
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorTags

open TapeWord

/-- Successor word classes for unsigned values zero through three and values at least four. -/
inductive Tag where
  | zero | one | two | three | large
  deriving DecidableEq

instance : Fintype Tag := derive_fintype% _

/-- States for remembering the low two bits and detecting set higher bits during a
little-endian tag scan. -/
inductive State where
  | first
  | second (low : Bool)
  | high (tag : Tag)
  | done (tag : Tag)
  deriving DecidableEq, Fintype

/-- The transition on one actual bit. -/
def advance : State → Bool → State
  | .first, b => .second b
  | .second low, b => .high (Tag.ofNat (low.toNat + 2 * b.toNat))
  | .high t, b => .high (if b then .large else t)
  | .done t, _ => .done t

/-- The tag when the source word has been exhausted. -/
def finish : State → Tag
  | .first => .zero
  | .second b => Tag.ofNat b.toNat
  | .high t | .done t => t

end RAMTape.SuccessorTags

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryControl
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

/-- Stack ports for the sorted block, predecessor, sent record, field width, saved bits, and
slot count. -/
inductive Port where
  | block | previous | sent | width | widthBack | saved | slots
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Select an adjacent-row read check or an outgoing-edge equality check. -/
inductive Mode where
  | row | edge
  deriving DecidableEq

instance : Fintype Mode := derive_fintype% _

/-- Control of the boundary pass, carrying accumulated validity through record scans,
restoration, and endpoint checks. -/
inductive Phase where
  | start
  | checkPrev (ok : Bool)
  | keepPrev (ok bit : Bool)
  | next (ok : Bool)
  | field (mode : Mode) (index : Fin 5) (ok : Bool) (phase : Field.State Flags)
  | restoreSlot (mode : Mode) (ok : Bool)
  | putSlot (mode : Mode) (ok bit : Bool)
  | checkSent (ok : Bool)
  | done (ok : Bool)
  deriving Fintype

/-- Assemble the seven boundary stacks from their bit lists. -/
def store (block previous sent width widthBack saved slots : List Bool) : Stacks Port
  | .block => block
  | .previous => previous
  | .sent => sent
  | .width => width
  | .widthBack => widthBack
  | .saved => saved
  | .slots => slots

/-- Route a field scanner to the predecessor on the left and to the block or sent field on the
right according to the mode. -/
def fieldPorts (m : Mode) : Field.Port → Port
  | .width => .width
  | .widthBack => .widthBack
  | .left => .previous
  | .right => if m = .row then .block else .sent
  | .saved => .saved

/-- Advance to the next of five fields, or latch the row or edge check and start restoring the
slot. -/
def afterField (m : Mode) (j : Fin 5) (ok : Bool) (f : Flags) : Phase :=
  if h : j.val+1 < 5 then .field m ⟨j.val+1, h⟩ ok (.tick f)
  else .restoreSlot m (ok && if m = .row then checked f else equalChecked f)

/-- Choose one of four fixed controls using the site's endpoint flags.
Neither the width nor the slot count occurs in the control type. -/
def code (hasPredecessor hasSuccessor : Bool) : StackCode Port Phase
  | .start => .goto (if hasPredecessor then .next true else .checkPrev true)
  | .checkPrev ok => .pop .previous fun b ↦ b.elim (.restoreSlot .row ok) (fun x ↦ .keepPrev (ok && !x) x)
  | .keepPrev ok x => .push .saved x (.checkPrev ok)
  | .next ok => .pop .slots fun b ↦ b.elim
      (if hasSuccessor then .field .edge 0 ok (.tick initial) else .checkSent ok)
      (fun _ ↦ .field .row 0 ok (.tick initial))
  | .field m j ok (.done f) => .goto (afterField m j ok f)
  | .field m j ok q => (Field.code (stepField j) q).rename (fieldPorts m) (.field m j ok)
  | .restoreSlot m ok => .pop .saved fun b ↦ b.elim (if m = .row then .next ok else .done ok)
      (fun x ↦ .putSlot m ok x)
  | .putSlot m ok x => .push .previous x (.restoreSlot m ok)
  | .checkSent ok => .pop .sent fun b ↦ b.elim (.done ok) (fun x ↦ .checkSent (ok && !x))
  | .done ok => .halt ok

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputRoutines
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

/-- Callable length-measuring pass from scan entry to its successful return. -/
def lengthRoutine := Routine.ofCode lengthCode .scan .done
/-- Callable self-delimiting prefix reader from entry to its successful return. -/
def prefixRoutine := Routine.ofCode prefixCode .entry .done

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeMapWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.WordCopy

variable {K : Type} (tmpPort outPort : K)
open Routine

/-- Copy a single popped bit to the accumulating record buffer and save it
temporarily for restoration. -/
def saveBit (f : Bool → Bool) (b : Bool) :=
  (Routine.push outPort (f b)).followedBy (Routine.push tmpPort b)

def save (f : Bool → Bool) (src : K) :=
  Routine.popLoop src (fun _ => true) (saveBit tmpPort outPort f false) (saveBit tmpPort outPort f true)

def restore (src : K) :=
  Routine.popLoop tmpPort (fun _ => true) (Routine.push src false) (Routine.push src true)

/-- Copy the source word to the reverse buffer bit by bit through the given Boolean map, then
restore the source from scratch. -/
def mapWord (f : Bool → Bool) (src : K) : FiniteRoutine K :=
  .ofRoutine ((save tmpPort outPort f src).followedBy (restore tmpPort src))

variable [DecidableEq K] {src : K}

def frame (src : K) (s : Stacks K) (x tmp buf : List Bool) : Stacks K :=
  fun j => if j = src then x else if j = tmpPort then tmp else if j = outPort then buf else s j

end RAMTape.WordCopy

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

/-- The five staged word fields, temporary copy stack, reverse buffer, free-slot counter,
zeros, and output of the record emitter. -/
inductive Port
  | field (i : Fin 5)
  | temp | reverseBuffer | remaining | zeros | output
  deriving DecidableEq, Fintype

/-- Copy one staged word into the reverse record buffer, restoring the source word afterward. -/
def appendWord (src : Port) : FiniteRoutine Port :=
  WordCopy.mapWord .temp .reverseBuffer id src

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

/-- Stacks for extracting one fixed-width word from the incident bit stream. -/
inductive WordPort where
  | input | width | tmp | out
  deriving DecidableEq

instance : Fintype WordPort := derive_fintype% _

/-- Control states for collecting a word, restoring its unary width, and rejecting an exhausted
incident stream. -/
inductive Phase where
  | collect | readBit | save (bit : Bool) | restore | put (bit : Bool) | mark | done | reject
  deriving DecidableEq, Fintype

/-- Read one field of the width given in unary, then restore its markers for the next field. -/
def wordCode : StackCode WordPort Phase
  | .collect => .pop .width fun mark => mark.elim .restore fun _ => .readBit
  | .readBit => .pop .input fun b => b.elim .reject .save
  | .save b => .push .tmp b .collect
  | .restore => .pop .tmp fun b => b.elim .done .put
  | .put b => .push .out b .mark
  | .mark => .push .width true .restore
  | .done => .halt true
  | .reject => .halt false

def wordStacks (input width tmp out : List Bool) : Stacks WordPort
  | .input => input
  | .width => width
  | .tmp => tmp
  | .out => out

open RAMLayout

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorRecord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

inductive CopyPort where
  | src | tmp | dst
  deriving DecidableEq

inductive CopyState where
  | read | save (b : Bool) | restore | putSource (b : Bool) | putRecord (b : Bool) | done
  deriving DecidableEq, Fintype

def copyCode : StackCode CopyPort CopyState
  | .read => .pop .src fun b => b.elim .restore .save
  | .save b => .push .tmp b .read
  | .restore => .pop .tmp fun b => b.elim .done .putSource
  | .putSource b => .push .src b (.putRecord b)
  | .putRecord b => .push .dst b .restore
  | .done => .halt true

def frame (x tmp dst : List Bool) : Stacks CopyPort
  | .src => x
  | .tmp => tmp
  | .dst => dst

def normal : CopyState → Bool
  | .done => true
  | _ => false

def copyPorts {K : Type} (src dst tmp : K) : CopyPort → K
  | .src => src
  | .tmp => tmp
  | .dst => dst

/-- Prepend the contents of one bit stack to another, preserving their order
and restoring the source. The temporary stack must start empty. -/
def prependCopy {K : Type} (src dst tmp : K) : FiniteRoutine K :=
  FiniteRoutine.ofStackCode copyCode (copyPorts src dst tmp) .read normal

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProbeWordLift
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP RAMTape SuccessorFields SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Clear the old copy, push its high zero, then prepend the low bits of the unchanged source. -/
def extendWord (src dst tmp : K) : FiniteRoutine K :=
  ((clear dst).followedBy (FiniteRoutine.ofRoutine (Routine.push dst false))).followedBy
    (prependCopy src dst tmp)

/-- Straight-line table of zero extensions, one per operand. -/
def extendAll {ι : Type} (tmp : K) (src dst : ι → K) : List ι → FiniteRoutine K
  | [] => .ret
  | k :: ks => (extendWord (src k) (dst k) tmp).followedBy (extendAll tmp src dst ks)

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamWordAssignments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamWords

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Overwrite a separate destination by the complete source word. -/
def assign (src dst tmp : K) : FiniteRoutine K :=
  (clear dst).followedBy (SuccessorFields.prependCopy src dst tmp)

end TeamWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstGuard

open VPVNP RAMTape BurstRAM TapeWord

/-- Original operands, their disposable copies, the common copy scratch, and the verdict stack. -/
inductive Port
  | address | length | cap | addressCopy | lengthCopy | capCopy | temp | flag
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- Three one-bit registers carried from a less significant column to the next. -/
structure Flags where
  carry : Bool
  nonzero : Bool
  borrow : Bool
  deriving DecidableEq, Fintype

def initial : Flags := ⟨false, false, false⟩

def next (f : Flags) (a q c : Bool) : Flags :=
  let digit := addBit f.carry a q
  ⟨digit.2, f.nonzero || digit.1, (subBit f.borrow c q).2⟩

def ok (f : Flags) : Bool := !f.borrow && !(f.carry && f.nonzero)

def test (f : Flags) («as» qs cs : List Bool) : Prop :=
  value qs + f.borrow.toNat ≤ value cs ∧
    value «as» + value qs + f.carry.toNat + f.nonzero.toNat ≤ 2^«as».length

instance (f : Flags) («as» qs cs : List Bool) : Decidable (test f «as» qs cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

inductive Phase
  | address (f : Flags)
  | length (f : Flags) (a : Bool)
  | cap (f : Flags) (a q : Bool)
  | finish (b : Bool)
  deriving Fintype

def readCopies : Routine Port Phase where
  entry := .address initial
  code
    | .address f => .pop .addressCopy fun v => some (v.elim (.finish (ok f)) (.length f))
    | .length f a => .pop .lengthCopy fun v => some (v.elim (.finish false) (.cap f a))
    | .cap f a q => .pop .capCopy fun v => some (v.elim (.finish false) (fun c => .address (next f a q c)))
    | .finish b => .push .flag b none

def frame (s : Stacks Port) («as» qs cs flags : List Bool) : Stacks Port
  | .addressCopy => «as» | .lengthCopy => qs | .capCopy => cs | .flag => flags
  | k => s k

/-- Fixed finite routine for validating one burst. It pushes one decision bit. -/
def program : FiniteRoutine Port :=
  (((SuccessorFields.prependCopy .address .addressCopy .temp).followedBy
     (SuccessorFields.prependCopy .length .lengthCopy .temp)).followedBy
     (SuccessorFields.prependCopy .cap .capCopy .temp)).followedBy (.ofRoutine readCopies)

/-- Input representation for the guard, including all four initially empty work stacks. -/
structure Ready {w : ℕ} (a q c : Word w) (s : Stacks Port) : Prop where
  /-- Little-endian address. -/
  address : s .address = wordBits a
  /-- Little-endian requested length. -/
  length : s .length = wordBits q
  /-- Little-endian public cap. -/
  cap : s .cap = wordBits c
  /-- No pending address-copy bits. -/
  addressCopy : s .addressCopy = []
  /-- No pending length-copy bits. -/
  lengthCopy : s .lengthCopy = []
  /-- No pending cap-copy bits. -/
  capCopy : s .capCopy = []
  /-- The shared copy scratch is clean. -/
  temp : s .temp = []

end TeamBurstGuard

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowAddressUnary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress.Unary

open TapeWord

/-- Stacks for high-bit-first binary input, the unary output and the scratch tally used while
doubling it. -/
inductive Port where | bits | out | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control for reading the next bit, doubling the unary accumulator, restoring its marks and
adding the bit. -/
inductive State where
  | read | double (b : Bool) | put₁ (b : Bool) | put₂ (b : Bool)
  | restore (b : Bool) | putBack (b : Bool) | extra | done
  deriving DecidableEq, Fintype

/-- Consume high-order bits first and update the unary offset by doubling and adding the
incoming bit. -/
def code : StackCode Port State
  | .read => .pop .bits fun x => x.elim .done .double
  | .double b => .pop .out fun x => x.elim (.restore b) (fun _ => .put₁ b)
  | .put₁ b => .push .tmp true (.put₂ b)
  | .put₂ b => .push .tmp true (.double b)
  | .restore b => .pop .tmp fun x => x.elim (if b then .extra else .read) (fun _ => .putBack b)
  | .putBack b => .push .out true (.restore b)
  | .extra => .push .out true .read
  | .done => .halt true

/-- Install the remaining binary input and unary encodings of the output and scratch counts. -/
def bank (xs : List Bool) (n k : ℕ) : Stacks Port
  | .bits => xs
  | .out => List.replicate n true
  | .tmp => List.replicate k true

def raw (xs out tmp : List Bool) : Stacks Port
  | .bits => xs
  | .out => out
  | .tmp => tmp

def eval (xs : List Bool) (n : ℕ) : ℕ := xs.foldl (fun a b => 2*a+b.toNat) n

/-- Convert the possibly toggled row address to the unary count used to fetch its partner
record. -/
def routine : FiniteRoutine Port := FiniteRoutine.ofStackCode code id .read (· == .done)

end RAMTape.SortRowAddress.Unary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeHandoffCodec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff.Codec

open VPVNP RAMTape BurstRAM

/-- Physical link, unary word width, scratch space, status and individual word stacks. -/
inductive Port (k : ℕ) where
  | wire | width | tmp | tag | field (i : Fin (k + 2))
  deriving DecidableEq, Fintype

variable {w k : ℕ}

theorem words_length (f : Frame w k) : f.words.length = k + 2 := by
  cases f <;> simp [Frame.words]

/-- The word held on an individual field stack after decoding. -/
def fields (f : Frame w k) (i : Fin (k + 2)) : List Bool :=
  wordBits (f.words.get (Fin.cast (words_length f).symm i))

/-- The wire before decoding, with the unary width and empty destination stacks. -/
def incoming (k w : ℕ) (raw : List Bool) : Stacks (Port k)
  | .wire => raw
  | .width => List.replicate w true
  | _ => []

/-- Physical status and words of a frame, with subsequent wire bits ready to read. -/
def bank (f : Frame w k) (suffix : List Bool) : Stacks (Port k)
  | .wire => suffix
  | .width => List.replicate w true
  | .tmp => []
  | .tag => [f.halted]
  | .field i => fields f i

def wordPorts (i : Fin (k + 2)) : SuccessorFields.WordPort → Port k
  | .input => .wire
  | .width => .width
  | .tmp => .tmp
  | .out => .field i

def readWord (i : Fin (k + 2)) : FiniteRoutine (Port k) :=
  .ofStackCode SuccessorFields.wordCode (wordPorts i) .collect (fun q => decide (q = .done))

def readWords : List (Fin (k + 2)) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (readWord i).followedBy (readWords is)

def afterRead (s : Stacks (Port k)) (data : Fin (k + 2) → List Bool)
    (is : List (Fin (k + 2))) (tail : List Bool) : Stacks (Port k)
  | .wire => tail
  | .field i => if i ∈ is then data i ++ s (.field i) else s (.field i)
  | p => s p

def readTag (k : ℕ) : FiniteRoutine (Port k) :=
  .ofRoutine (Routine.popCase .wire (Routine.halt false)
    (Routine.push .tag false) (Routine.push .tag true))

/-- Pop the status and then the fixed number of word fields. A missing tag or
premature end in a word reaches a rejecting halt. -/
def decode (k : ℕ) : FiniteRoutine (Port k) :=
  (readTag k).followedBy (readWords (List.finRange (k + 2)))

end TeamTapeHandoff.Codec

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowAddressScan
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress.IndexScan

open TapeWord

/-- Read a little-endian bit with zero extension. -/
def read : ℕ → List Bool → Bool
  | _, [] => false
  | 0, b :: _ => b
  | j+1, _ :: bs => read j bs

/-- Toggle a bit within a fixed width. An out-of-range index preserves the word. -/
def flip : ℕ → List Bool → List Bool
  | _, [] => []
  | 0, b :: bs => (!b) :: bs
  | j+1, b :: bs => b :: flip j bs

@[simp] theorem length_flip (j : ℕ) (xs : List Bool) : (flip j xs).length = xs.length := by
  induction xs generalizing j with
  | nil => simp [flip]
  | cons b xs ih => cases j <;> simp [flip, ih]

/-- The bit stream, unary position counter, reverse buffer and one-bit result of an indexed
address scan. -/
inductive Port where | bits | count | rev | flag
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control for consuming the unary index, recording or flipping the addressed bit, draining
the remaining stream and reporting the result. -/
inductive State where
  | scan | count (b : Bool) | write (b : Bool) (found : Option Bool)
  | rest (b : Bool) | clear (b : Bool) | report (b : Bool) | done
  deriving DecidableEq, Fintype

/-- The same scan is used in two modes. A read returns the observed bit.
A partner scan emits the modified word in high-to-low order and returns
whether the stride bit belongs to the row. -/
def code (peer : Bool) : StackCode Port State
  | .scan => .pop .bits fun x => x.elim (.clear false) .count
  | .count b => .pop .count fun x => x.elim (.write (!b) (some b)) (fun _ => .write b none)
  | .write b found =>
    let next := found.elim .scan .rest
    if peer then .push .rev b next else .goto next
  | .rest b => .pop .bits fun x => x.elim (.clear (peer || b)) (fun z => .write z (some b))
  | .clear b => .pop .count fun x => x.elim (.report b) (fun _ => .clear b)
  | .report b => .push .flag b .done
  | .done => .halt true

/-- Install the source bits, remaining count, reversed bits and result flag on their
indexed-scan ports. -/
def bank (xs count rev flag : List Bool) : Stacks Port
  | .bits => xs
  | .count => count
  | .rev => rev
  | .flag => flag

/-- Read the requested bit with zero extension, or in peer mode toggle it when present and
produce the reversed partner bits and local-stride flag. -/
def routine (peer : Bool) : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (code peer) id .scan (· == .done)

end RAMTape.SortRowAddress.IndexScan

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowAddress
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress

open BurstRAM TapeWord

/-- The phase and stride bit positions queried in the global wire address to determine the
comparator orientation. -/
inductive Axis where | phase | stride
  deriving DecidableEq

instance : Fintype Axis := derive_fintype% _

/-- Ports for the row and site indices, stage parameters, orientation and partner decisions,
and scratch for bit scans and unary conversion. -/
inductive Port where
  | row | site | index (axis : Axis) | orientation | offset | localFlag
  | observed (axis : Axis) | bits | count | rev | tmp
  deriving DecidableEq, Fintype

/-- The unary index of the stride bit used for both orientation and partner selection. -/
abbrev Port.stride : Port := .index .stride

abbrev marks (n : ℕ) := List.replicate n true

structure Work where
  observed : Axis → List Bool := fun _ => []
  orientation : List Bool := []
  localFlag : List Bool := []
  offset : ℕ := 0
  bits : List Bool := []
  count : List Bool := []
  rev : List Bool := []

def number (a j : ℕ) : Axis → ℕ
  | .phase => a
  | .stride => j

def frame (row site : List Bool) (a j : ℕ) (s : Work) : Stacks Port
  | .row => row
  | .site => site
  | .index ax => marks (number a j ax)
  | .observed ax => s.observed ax
  | .orientation => s.orientation
  | .offset => marks s.offset
  | .localFlag => s.localFlag
  | .bits => s.bits
  | .count => s.count
  | .rev => s.rev
  | .tmp => []

def copy (src dst : Port) := SuccessorFields.prependCopy src dst .tmp

def scanPorts (flag : Port) : IndexScan.Port → Port
  | .bits => .bits
  | .count => .count
  | .rev => .rev
  | .flag => flag

def readWire (axis : Axis) : FiniteRoutine Port :=
  (((copy .site .bits).followedBy (copy .row .bits)).followedBy
    (copy (.index axis) .count)).followedBy ((IndexScan.routine false).onPorts (scanPorts (.observed axis)))

inductive EqState where | phase | stride (x : Bool) | emit (b : Bool) | done
  deriving DecidableEq, Fintype

def eqCode : StackCode Port EqState
  | .phase => .pop (.observed .phase) fun x => .stride (x.getD false)
  | .stride x => .pop (.observed .stride) fun y => .emit (x == y.getD false)
  | .emit b => .push .orientation b .done
  | .done => .halt true

def equalBits : FiniteRoutine Port := FiniteRoutine.ofStackCode eqCode id .phase (· == .done)

def unaryPorts : Unary.Port → Port
  | .bits => .rev
  | .out => .offset
  | .tmp => .tmp

def offsetRoutine : FiniteRoutine Port :=
  (((copy .row .bits).followedBy (copy .stride .count)).followedBy
    ((IndexScan.routine true).onPorts (scanPorts .localFlag))).followedBy (Unary.routine.onPorts unaryPorts)

/-- All input-dependent parameters are bit stacks. The instruction table is fixed. -/
def routine : FiniteRoutine Port :=
  (((readWire .phase).followedBy (readWire .stride)).followedBy equalBits).followedBy offsetRoutine

/-- Initialize the row-address machine with the given row and site bits, unary phase and
stride, and empty work stacks. -/
def initial (row site : List Bool) (a j : ℕ) : Stacks Port := frame row site a j {}

/-- The three outputs are a one-bit orientation, a one-bit local stride indicator,
and the unary record offset. The original row, site and both counters are retained. -/
def final (row site : List Bool) (a j : ℕ) (keepMin localStride : Bool) (offset : ℕ) : Stacks Port :=
  frame row site a j {orientation := [keepMin], localFlag := [localStride], offset := offset}

/-- Tick allowance for the indexed phase and stride reads and conversion of the possibly
toggled h-bit row index to a unary offset. -/
def budget (h d a j : ℕ) : ℕ := 28*h+16*d+6*a+12*j+7*2^h+29

end RAMTape.SortRowAddress

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortScheduleFields
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort RAMLayout

/-- Physical layer number, present only for cross-site comparisons. -/
def exchangeNumber {b : ℕ} (h : ℕ) (s : Stage b) : Option ℕ :=
  if h ≤ s.stride then some (layerCount (s.phase-h-1) + (s.phase-s.stride-1)) else none

variable {d H w : ℕ}

/-- The two contiguous directions reserved for a physical layer ordinal. -/
def fieldPair (incident : Fin (width d H w) → Bool) (i : ℕ) : List Bool :=
  if hi : i < layerCount d then
    let layer := (layerEquiv d).symm ⟨i, hi⟩
    (List.ofFn fun j : Fin (blockBits H w) => incident (offset d H w (.inr (layer, 0, j)))) ++
      (List.ofFn fun j : Fin (blockBits H w) => incident (offset d H w (.inr (layer, 1, j))))
  else []

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeCoefficient
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine Turing BurstRAM

variable {k : ℕ} {Q : Type*} [Fintype Q]

/-- Put the input word on the first stack and initialize the others to empty. -/
def inputStacks (input : Word) : Stacks (Fin (k+1)) := Fin.cons input (fun _ => [])

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSignedStack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {k : ℕ} {Q : Type*}

/-- Signed leaves of a stack program. A control label fixes the sign on an accepting halt. -/
def paths {K : Type*} [DecidableEq K] (code : StackCode K Q) (neg : Q → Bool) : ℕ → Q → Stacks K → ℤ
  | 0, _, _ => 0
  | n + 1, q, s => match code q with
    | .push i b r => paths code neg n r (Function.update s i (b :: s i))
    | .pop i f => paths code neg n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto r => paths code neg n r s
    | .choose low high => paths code neg n low s + paths code neg n high s
    | .halt accept => TeamTape.haltWeight accept (neg q)

/-- Only ready phases of the stack interpreter can reach a halt instruction. -/
def phaseNegative (neg : Q → Bool) : Phase k Q → Bool
  | .ready q => neg q
  | _ => false

variable [Fintype Q]

/-- The actual signed two-tape table for a finite stack machine. -/
noncomputable abbrev machine (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q) : VPVNP.UniversalMachine.Program :=
  TeamTape.table (.ready start) (rows code) (phaseNegative neg)

end TeamStack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeNamed
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

namespace StackCompiler

open UniversalMachine BurstRAM

variable {K Q : Type*} [Fintype K] [DecidableEq K]

/-- The physical compiler uses a spare positive port to avoid subtracting
one from the bank size when moving the designated input to port zero. -/
noncomputable def labeledPort (inputPort p : K) : Fin (Fintype.card K + 1) :=
  if p = inputPort then 0 else (Fintype.equivFin K p).succ

/-- Relocate the named stack instructions to numerical stack indices. -/
noncomputable def labeledCode (inputPort : K) (code : StackCode K Q) : StackCode (Fin (Fintype.card K + 1)) Q :=
  fun q => (code q).rename (labeledPort inputPort) id

/-- Initialize the designated input stack with the raw input word. -/
def labeledInput (inputPort : K) (raw : Word) : Stacks K :=
  fun p => if p = inputPort then raw else []

variable [Fintype Q]

end StackCompiler
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAOperand
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM

variable {r k w : ℕ}

/-- The port avoids work stacks 14 and 15, both reserved by operand copying. -/
def copySafe (i : Port r k) := i ≠ .work 14 ∧ i ≠ .work 15

/-- Route a copying scan to the source, destination, and the two reserved work stacks. -/
def copyPorts (src dst : Port r k) : ScanPort → Port r k
  | .left => src
  | .right => .work 14
  | .tmp => .work 15
  | .out => dst

def operandReturn {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

/-- Copy a word from the source port to the destination with the finite operand scan. -/
def loadOperand (src dst : Port r k) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code Operand.copyBit) (copyPorts src dst) (.clear ()) operandReturn

/-- Clear a stack by popping until the first empty test. -/
def clearPort (i : Port r k) : FiniteRoutine (Port r k) := FiniteRoutine.ofRoutine {
  entry := ()
  code := fun _ => .pop i fun b => b.map fun _ => () }

/-- Load a fixed natural literal into the destination register using the persistent word to
determine the bit width. -/
def loadLiteral (n : ℕ) (dst : Fin r) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code (Operand.literalBit n)) (copyPorts .persistent (.reg dst))
    (.clear (Fin.last n)) operandReturn

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordComparison
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Comparison

open RAMTape BurstRAM

/-- Equality and unsigned less-than operations used by word-RAM conditional branches. -/
inductive Op where
  | eq | lt
  deriving DecidableEq

/-- Initialize the equality flag to true or the subtraction borrow to false. -/
def Op.initial : Op → Bool
  | .eq => true
  | .lt => false

/-- Update the equality flag and emit zero, or perform a subtraction bit step to update the
less-than borrow. -/
def Op.step : Op → Bool → Bool → Bool → Bool × Bool
  | .eq => fun c x y => (false, c && (x == y))
  | .lt => subBit

/-- Evaluate the selected equality or unsigned less-than test directly on two fixed-width
words. -/
def Op.eval {w : ℕ} : Op → Word w → Word w → Bool
  | .eq, a, b => decide (a = b)
  | .lt, a, b => decide (a < b)

/-- Control states for executing the comparison bit scan and returning its branch decision. -/
inductive State where
  | scan (q : ScanState) | done (branch : Bool)
  deriving DecidableEq, Fintype

/-- Install the word scan, using its terminal flag while draining the output. -/
def code (op : Op) : StackCode ScanPort State
  | .scan (.done f) => .pop .out fun b => b.elim (.done f) fun _ => .scan (.done f)
  | .scan q => (scanCode op.step q).rename id State.scan
  | .done _ => .halt true

end TapeWord.Comparison

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISAComparison
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ}

def comparisonPorts : ScanPort → Port r k
  | .left => .work 0
  | .right => .work 1
  | .tmp => .work 2
  | .out => .work 3

def testRoutine (op : Comparison.Op) : FiniteRoutine (Port r k) := FiniteRoutine.ofRoutine {
  entry := Comparison.State.scan (.left op.initial)
  code := fun
    | .done bit => .push (.work 0) bit none
    | q@(.scan _) => (Comparison.code op q).rename comparisonPorts some }

/-- Stage both operands, run the comparison, and return with one decision bit. -/
def compareRegs (op : Comparison.Op) (x y : Fin r) : FiniteRoutine (Port r k) :=
  ((loadOperand (.reg x) (.work 0)).followedBy (loadOperand (.reg y) (.work 1))).followedBy
    (testRoutine op)

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordISAClear
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

variable {r k : ℕ}

/-- Clear each listed port by popping its bits until the stack is empty, then return. -/
def clearList : List (Port r k) → FiniteRoutine (Port r k)
  | [] => .ret
  | k :: ks => (clearPort k).followedBy (clearList ks)

/-- Clearing a stack twice has the same result as clearing it once. -/
def cleared (ks : List (Port r k)) (s : Stacks (Port r k)) : Stacks (Port r k) := fun i => if i ∈ ks then [] else s i

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeISASemantics
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

/-- Typed instruction exit carrying the next counter, a choice, an external access, a returned
state, or a halt decision. -/
inductive Callback (p r : ℕ) where
  | next (pc : Fin p)
  | choose (yes no : Fin p)
  | read (dst addr : Fin r) (next : Fin p)
  | write (addr src : Fin r) (next : Fin p)
  | returnState (src : Fin r)
  | accept
  | reject
  deriving DecidableEq, Fintype

variable {v w p r k : ℕ}

/-- Native continuation represented by the exit label and the resulting
architectural bank. The outer call controller handles the read answer and the
binary choice. -/
def Callback.action (cb : Callback p r) (c : LogConfig w p r) : CallAction w (LogConfig w p r) :=
  match cb with
  | .next j => .localStep {c with pc := j}
  | .choose yes no => .branch fun b => {c with pc := if b then yes else no}
  | .read dst addr j => .read (c.reg addr) fun x => {c with pc := j, reg := Function.update c.reg dst x}
  | .write addr src j => .write (c.reg addr) (c.reg src) {c with pc := j}
  | .returnState src => .finish (some (c.reg src))
  | .accept => .finish none
  | .reject => .reject

/-- The fields written by deterministic instruction preparation. The program
counter belongs to the finite control and is set by `Callback.action`. -/
def post (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) : LogConfig w p r :=
  match i with
  | .constant dst val _ => {c with reg := Function.update c.reg dst (Fin.ofNat _ val.val)}
  | .publicWord dst j _ => {c with reg := Function.update c.reg dst (pub j)}
  | .stateWord dst _ => {c with reg := Function.update c.reg dst c.persistent}
  | .copy dst src _ => {c with reg := Function.update c.reg dst (c.reg src)}
  | .binary op dst x y _ => {c with reg := Function.update c.reg dst (op.eval (c.reg x) (c.reg y))}
  | .loadPrivate dst addr _ => {c with reg := Function.update c.reg dst (WriteLog.memory c.writes (c.reg addr))}
  | .storePrivate addr src _ => {c with writes := (c.reg addr, c.reg src) :: c.writes}
  | _ => c

/-- Determine an instruction’s typed exit, using the supplied test bit to select the target of
a conditional jump. -/
def exitFor (i : Instr v p r k) (test : Bool) : Callback p r :=
  match i with
  | .constant _ _ j | .publicWord _ _ j | .stateWord _ j | .copy _ _ j | .binary _ _ _ _ j
  | .loadPrivate _ _ j | .storePrivate _ _ j => .next j
  | .jumpEq _ _ yes no | .jumpLt _ _ yes no => .next (if test then yes else no)
  | .choose yes no => .choose yes no
  | .readExternal dst addr j => .read dst addr j
  | .writeExternal addr src j => .write addr src j
  | .returnState src => .returnState src
  | .accept => .accept
  | .reject => .reject

/-- Only conditional jumps leave a single-bit test result for the dispatcher. -/
def jumpTest (i : Instr v p r k) (c : LogConfig w p r) : Option Bool :=
  match i with
  | .jumpEq x y _ _ => some (Comparison.Op.eq.eval (c.reg x) (c.reg y))
  | .jumpLt x y _ _ => some (Comparison.Op.lt.eval (c.reg x) (c.reg y))
  | _ => none

theorem callback_action (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    (exitFor i ((jumpTest i c).getD false)).action (post i pub c) = (i.resize w).runLogged pub c := by
  cases i <;> simp [jumpTest, exitFor, Callback.action, post, Instr.resize, Instr.runLogged,
    Instr.run, LogConfig.denote, Instr.nextLog, CallAction.mapState, Config.put, Config.store,
    Comparison.Op.eval] <;> rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeAddressLogLoad
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Split after the first matching entry, or after the entire log on a miss. -/
def scanSplit (a : Word w) : WriteLog w → WriteLog w × WriteLog w
  | [] => ([], [])
  | (k, v) :: tail =>
    if a = k then ([(k, v)], tail)
    else let cut := scanSplit a tail; ((k, v) :: cut.1, cut.2)

/-- Cost up to the rewind of the key stream. An unsuccessful final empty
test includes making the zero result and restoring the query. -/
def seekCost (a : Word w) : WriteLog w → ℕ
  | [] => 5 * w + 3
  | (k, _) :: tail => if a = k then 9 * w + 4 else 8 * w + 4 + seekCost a tail

def start (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  {s with
    q := wordBits a, ks := keys log, vs := values log, marks := List.replicate log.length true,
    sq := [], so := []}

def finish (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  let cut := scanSplit a log
  {s with
    q := wordBits a, ks := keys cut.2, vs := values cut.2, marks := List.replicate cut.2.length true,
    sq := [], so := (wordBits (WriteLog.memory log a)).reverse,
    sk := (keys cut.1).reverse ++ s.sk, sv := (values cut.1).reverse ++ s.sv,
    sm := List.replicate cut.1.length true ++ s.sm}

def advanced (s : Bank) (k v : Word w) : Bank :=
  {s with sk := (wordBits k).reverse ++ s.sk, sv := (wordBits v).reverse ++ s.sv, sm := true :: s.sm}

def afterEntry (a k v : Word w) (tail : WriteLog w) (s : Bank) : Bank :=
  {start a tail (advanced s k v) with so := if a = k then (wordBits v).reverse else []}

/-- The load includes rewinding the visited keys, values, occupancy marks and output. -/
def loadCost (a : Word w) (log : WriteLog w) : ℕ :=
  let n := (scanSplit a log).1.length
  seekCost a log + (2 * (n * w + n * w + n + w) + 4)

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePrivateISAKernels
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Scan the private log for a staged address. -/
def logLoad : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.loadCode Port.logPort .record (fun q => decide (q = .done))

/-- Add the staged address and value to the head of the private log. -/
def logStore : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.storeCode Port.logPort .readKey (fun q => decide (q = .done))

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePrivateISALoad
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

/-- Stage the address before overwriting the destination, look it up in the private write log,
copy the result to the destination, and clear both staging stacks. -/
def loadPrivate (dst addr : Fin r) : FiniteRoutine (Port r k) :=
  (((loadOperand (.reg addr) (.logPort .query)).followedBy logLoad).followedBy
    (loadOperand (.logPort .out) (.reg dst))).followedBy
      ((clearPort (.logPort .query)).followedBy (clearPort (.logPort .out)))

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePrivateISAStore
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Execute the private store with its two source registers fixed by the
instruction table. -/
def storePrivate (addr src : Fin r) : FiniteRoutine (Port r k) :=
  (loadOperand (.reg addr) (.logPort .query)).followedBy <|
    (loadOperand (.reg src) (.logPort .out)).followedBy <|
      logStore.followedBy <|
        (clearPort (.logPort .query)).followedBy (clearPort (.logPort .out))

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundaryRecord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary

/-- In row mode the right stream is the remaining block. In edge mode it is
the outgoing message. The other stream is left untouched by the field pass. -/
def recordView (m : Mode) (left right other width widthBack saved slots : List Bool) : Stacks Port :=
  match m with
  | .row => store right left other width widthBack saved slots
  | .edge => store other left right width widthBack saved slots

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeBoundary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary

variable {w : ℕ}

abbrev tally (n : ℕ) := List.replicate n true

/-- Exact number of elementary stack steps, independent of the record bits. -/
def work (hasPredecessor hasSuccessor : Bool) (B w : ℕ) : ℕ :=
  (1 + if hasPredecessor then 0 else 20*w+2) + B*(45*w+17) + if hasSuccessor then 45*w+17 else 5*w+2

end RAMTape.Boundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorDispatch
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorEnds

open BurstRAM

variable {K : Type}

abbrev Labels (body : Bool → Bool → FiniteRoutine K) :=
  State ⊕ (Σ flags : Bool × Bool, (body flags.1 flags.2).State)

/-- Scan the address for outgoing and incoming edges, restore it, then enter the continuation
selected by the two flags. -/
def dispatch (src tmp : K) (body : Bool → Bool → FiniteRoutine K) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := .inl (.read false false)
    code
      | .inl (.done outgoing incoming) =>
        .goto (some (.inr ⟨(outgoing, incoming), (body outgoing incoming).body.entry⟩))
      | .inl q => (code src tmp q).rename id (some ∘ Sum.inl)
      | .inr ⟨f, q⟩ => (body f.1 f.2).body.install (fun q ↦ .inr ⟨f, q⟩) none q
    } : Routine K (Labels body))

end RAMTape.SuccessorEnds

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSiteTerminal
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteTerminal

open BurstRAM Boundary RAMBoundary

variable {K : Type} [DecidableEq K]

def branch (ports : Boundary.Port → K) (flags : K) (outgoing incoming : Bool) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := .start
    code
      | .done b => .push flags b none
      | q => (Boundary.code incoming outgoing q).rename ports some
  } : Routine K Boundary.Phase)

noncomputable def after (ports : Boundary.Port → K) (s : Stacks K) (hp hs : Bool)
    {w : ℕ} (previous sent : RawSlot w) (xs : List (RawSlot w)) : Stacks K :=
  let last := (rows previous xs (hp || (recordBytes previous).all (!·))).1
  installStacks ports s (store [] (recordBytes (if hs then sent else last)) [] (List.replicate w true) [] [] [])

/-- Prepare the final sorted block, the predecessor and sent boundary records, a unary
word-width counter and one marker per slot for the boundary scan. -/
def inputs {w : ℕ} (previous sent : RawSlot w) (xs : List (RawSlot w)) : Stacks Boundary.Port :=
  store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
    (List.replicate xs.length true)

def verdicts (flags : K) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := none
    code
      | none => .pop flags fun bit => some (if bit.isNone then some true else
          if bit = some true then none else some false)
      | some b => .halt b
  } : Routine K (Option Bool))

/-- Use the site address to choose the endpoint checks, scan the sorted records, then halt with
the conjunction of the scan verdict and the accumulated sort flags. -/
def routine (ports : Boundary.Port → K) (addr tmp flags : K) : FiniteRoutine K :=
  (SuccessorEnds.dispatch addr tmp (branch ports flags)).followedBy (verdicts flags)

/-- Tick allowance for selecting the endpoint case, checking the sorted records and consuming
every accumulated verdict flag. -/
def steps (d w B : ℕ) (v : Word d) (flags : List Bool) : ℕ :=
  flags.length+3+(4*d+3+(Boundary.work (decide (0<v.val)) (decide (v.val+1<2^d)) B w+1))

variable (ports : Boundary.Port → K) (hi : Function.Injective ports) (addr tmp flags : K)
  (hat : addr ≠ tmp) (hf : ∀ j, ports j ≠ flags) {w d : ℕ} (prev sent : RawSlot w)
  (xs : List (RawSlot w)) (v : Word d) (s : Stacks K)
  (ha : s addr = BurstRAM.wordBits v) (ht : s tmp = []) (hb : ∀ j, s (ports j) = inputs prev sent xs j)

include hi hat hf ha ht hb

end RAMTape.SiteTerminal

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortCompareBits
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMSort RAMBoundary TapeWord

/-- A low-order result is retained only while all remaining high bits agree. -/
def orderStep (o : Ordering) (a b : Bool) : Ordering :=
  if a = b then o else if a then .gt else .lt

def orderWith (a b : ℕ) (tie : Ordering) : Ordering :=
  if a < b then .lt else if b < a then .gt else tie

/-- Finite state of one word scan. The bounded tag observations also detect
an all-zero payload word without storing its numerical value. -/
structure WordState where
  /-- Finite tag-decoder state summarizing the bits scanned so far in the left word. -/
  lhs : SuccessorTags.State
  /-- Finite tag-decoder state summarizing the bits scanned so far in the right word. -/
  rhs : SuccessorTags.State
  /-- Unsigned order of the two little-endian prefixes. A later unequal pair of bits supersedes
  the earlier order. -/
  ord : Ordering
  deriving DecidableEq

instance sorterOrderingFintype : Fintype Ordering := ⟨{.lt,.eq,.gt}, fun q ↦ by cases q <;> simp⟩

instance : Fintype WordState := derive_fintype% _

/-- Start a field comparison with both tag decoders empty and the operand words provisionally
equal. -/
def WordState.start : WordState := ⟨.first,.first,.eq⟩

/-- Feed one bit from each operand to its tag decoder and update the unsigned order at this bit
position. -/
def WordState.step (s : WordState) (x y : Bool) : WordState :=
  ⟨SuccessorTags.advance s.lhs x, SuccessorTags.advance s.rhs y, orderStep s.ord x y⟩

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortDecision
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMBoundary RAMSort RAMSerialization SuccessorTags

/-- Information retained about one field after scanning both words, including each decoded tag
category and their unsigned comparison. -/
structure Observation where
  /-- Tag category assigned to the left word, distinguishing zero, one, two, three and larger
  values. -/
  left : Tag
  /-- Tag category assigned to the right word using the same finite decoder. -/
  right : Tag
  /-- Unsigned ordering of the two field words after the scan completes. -/
  ord : Ordering
  deriving DecidableEq

instance : Fintype Observation := derive_fintype% _

/-- One comparison observation for each of the five fields of the paired records. -/
abbrev RecordInfo := Fin 5 → Observation

/-- Finish both tag decoders and retain the word ordering from the completed field scan. -/
def observe (s : WordState) : Observation := ⟨finish s.lhs, finish s.rhs, s.ord⟩

/-- The five field observations computed directly from two raw records' natural word values. -/
def expected {w : ℕ} (a b : RawSlot w) : RecordInfo := fun i ↦
  ⟨Tag.ofNat (a i).val, Tag.ofNat (b i).val, compare (a i).val (b i).val⟩

/-- Recognize the three occupied record tags, one through three. -/
def used : Tag → Bool
  | .one | .two | .three => true
  | _ => false

def probe : Tag → Bool
  | .zero | .one => false
  | _ => true

/-- Return the left-first verdict for an unequal comparison and use the supplied secondary
verdict to break equality. -/
def chooseOrder : Ordering → Bool → Bool
  | .lt, _ => true
  | .gt, _ => false
  | .eq, tie => tie

/-- The initialized-address flag is between the address and the timestamp.
The value is consulted only after equal timestamp and kind. -/
def leDecision (f : RecordInfo) : Bool :=
  if used (f 0).right then
    if used (f 0).left then
      chooseOrder (f 1).ord (chooseOrder (compare (probe (f 0).left).toNat (probe (f 0).right).toNat)
        (chooseOrder (f 3).ord (chooseOrder (f 4).ord (chooseOrder (f 0).ord (chooseOrder (f 2).ord true)))))
    else false
  else true

/-- An occupied tag may carry data fields, while an empty record must have all five fields
zero. -/
def canonical (f : Fin 5 → Tag) : Bool := used (f 0) || decide (∀ j, f j = .zero)

/-- Check equality of all five fields of the compared records. -/
def equalDecision (f : RecordInfo) : Bool := decide (∀ i, (f i).ord = .eq)

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeDivisionCore
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

/-- Ports for the dividend, its reversed feed, divisor, quotient, remainder, and three
trial-subtraction stacks. -/
inductive Port where
  | input | feed | divisor | remainder | quotient | saved | original | difference
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control of restoring division, including dividend reversal, zero-divisor handling, trial
subtraction, and quotient-bit emission. -/
inductive State where
  | reverseInput | saveInput (b : Bool)
  | init (nonzero : Bool) | saveInit (d nonzero : Bool) | initZero (nonzero : Bool)
  | restoreInit (nonzero : Bool) | putInit (d nonzero : Bool)
  | clearRemainder | zeroLoop | zeroQuot (b : Bool) | zeroRem (b : Bool)
  | outer
  | forward (borrow prev : Bool) | readR (borrow prev d : Bool)
  | saveD (d orig result borrow prev : Bool) | saveOrig (orig result borrow prev : Bool)
  | saveDiff (result borrow prev : Bool)
  | restore (borrow : Bool) | putD (d borrow : Bool)
  | readOrig (borrow : Bool) | readDiff (orig borrow : Bool)
  | putR (b borrow : Bool) | digit (borrow : Bool)
  | done | reject
  deriving DecidableEq, Fintype

/-- Perform binary restoring division from the most significant dividend bit. For a zero
divisor emit a zero quotient and return the dividend as the remainder. -/
def code : StackCode Port State
  | .reverseInput => .pop .input (fun | none => .init false | some b => .saveInput b)
  | .saveInput b => .push .feed b .reverseInput
  | .init nonzero => .pop .divisor
      (fun | none => .restoreInit nonzero | some d => .saveInit d (nonzero || d))
  | .saveInit d nonzero => .push .saved d (.initZero nonzero)
  | .initZero nonzero => .push .remainder false (.init nonzero)
  | .restoreInit nonzero => .pop .saved
      (fun | none => if nonzero then .outer else .clearRemainder | some d => .putInit d nonzero)
  | .putInit d nonzero => .push .divisor d (.restoreInit nonzero)
  | .clearRemainder => .pop .remainder (fun | none => .zeroLoop | some _ => .clearRemainder)
  | .zeroLoop => .pop .feed (fun | none => .done | some b => .zeroQuot b)
  | .zeroQuot b => .push .quotient false (.zeroRem b)
  | .zeroRem b => .push .remainder b .zeroLoop
  | .outer => .pop .feed (fun | none => .done | some b => .forward false b)
  | .forward borrow prev => .pop .divisor
      (fun | none => .restore (subBit borrow prev false).2 | some d => .readR borrow prev d)
  | .readR borrow prev d => .pop .remainder (fun
      | none => .reject
      | some r =>
        let t := subBit borrow prev d
        .saveD d prev t.1 t.2 r)
  | .saveD d orig result borrow prev => .push .saved d (.saveOrig orig result borrow prev)
  | .saveOrig orig result borrow prev => .push .original orig (.saveDiff result borrow prev)
  | .saveDiff result borrow prev => .push .difference result (.forward borrow prev)
  | .restore borrow => .pop .saved (fun | none => .digit borrow | some d => .putD d borrow)
  | .putD d borrow => .push .divisor d (.readOrig borrow)
  | .readOrig borrow => .pop .original (fun | none => .reject | some b => .readDiff b borrow)
  | .readDiff orig borrow => .pop .difference (fun
      | none => .reject
      | some diff => .putR (if borrow then orig else diff) borrow)
  | .putR b borrow => .push .remainder b (.restore borrow)
  | .digit borrow => .push .quotient (!borrow) .outer
  | .done => .halt true
  | .reject => .halt false

/-- Bit stacks for restoring division, including the trial remainder and difference used to
resolve each quotient digit. -/
structure Data where
  /-- Dividend bits before reversal into most-significant-first order. -/
  input : List Bool
  /-- Remaining dividend bits in the order in which division consumes them. -/
  feed : List Bool
  /-- Divisor word restored after every trial subtraction. -/
  divisor : List Bool
  /-- Current partial remainder of the division. -/
  remainder : List Bool
  /-- Quotient digits accumulated as the dividend bits are consumed. -/
  quotient : List Bool
  /-- Divisor bits held temporarily during initialization or trial subtraction. -/
  saved : List Bool
  /-- Candidate remainder bits saved before subtraction for the borrow case. -/
  original : List Bool
  /-- Trial-difference bits saved for the case in which subtraction succeeds. -/
  difference : List Bool

/-- Read the division bank by its stack port. -/
def Data.stacks (s : Data) : Stacks Port
  | .input => s.input
  | .feed => s.feed
  | .divisor => s.divisor
  | .remainder => s.remainder
  | .quotient => s.quotient
  | .saved => s.saved
  | .original => s.original
  | .difference => s.difference

/-- Replace one of the eight division stacks. -/
def Data.set (s : Data) : Port → List Bool → Data
  | .input, x => {s with input := x}
  | .feed, x => {s with feed := x}
  | .divisor, x => {s with divisor := x}
  | .remainder, x => {s with remainder := x}
  | .quotient, x => {s with quotient := x}
  | .saved, x => {s with saved := x}
  | .original, x => {s with original := x}
  | .difference, x => {s with difference := x}

theorem Data.set_stacks (s : Data) (i : Port) (xs : List Bool) :
    (s.set i xs).stacks = Function.update s.stacks i xs := by
  funext j
  cases i <;> cases j <;> rfl

/-- One deterministic transition, written using concrete record projections
to simplify the verified word-level macros. -/
def tick (q : State) (s : Data) : Option (State × Data) :=
  match code q with
  | .pop k f => some (f (s.stacks k).head?, s.set k (s.stacks k).tail)
  | .push k b next => some (next, s.set k (b :: s.stacks k))
  | .goto next => some (next, s)
  | .choose _ _ | .halt _ => none

/-- An execution of the division control between two states and banks in exactly the given
number of stack steps. -/
abbrev Run (n : ℕ) (q : State) (s : Data) (q' : State) (t : Data) :=
  StackRuns code n q s.stacks q' t.stacks

theorem stepOfTick {q q' : State} {s t : Data} (h : tick q s = some (q', t)) :
    StackStep code q s.stacks q' t.stacks := by
  unfold tick at h
  cases hc : code q with
  | push k b next =>
    rw [hc] at h
    cases h
    rw [Data.set_stacks]
    exact .push hc
  | pop k f =>
    rw [hc] at h
    cases h
    rw [Data.set_stacks]
    exact .pop hc
  | goto next => rw [hc] at h; cases h; exact .goto hc
  | choose | halt => simp [hc] at h

theorem prepend {q q' t : State} {s s' u : Data} {n : ℕ}
    (h : tick q s = some (q', s')) (tail : Run n q' s' t u) : Run (n + 1) q s t u :=
  .cons (stepOfTick h) tail

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeDivisionForward
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

theorem forwardBit (feed q d r saved orig diff : List Bool) (c prev a b : Bool) :
    Run 5 (.forward c prev) ⟨[], feed, a :: d, b :: r, q, saved, orig, diff⟩
      (.forward (subBit c prev a).2 b)
      ⟨[], feed, d, r, q, a :: saved, prev :: orig, (subBit c prev a).1 :: diff⟩ := by
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  exact .nil ..

theorem forwardAux (feed q d r saved orig diff : List Bool)
    (c prev : Bool) (hlen : r.length = d.length) :
    let candidate := prev :: r
    let trial := subScan c candidate (d ++ [false])
    Run (5 * d.length + 1) (.forward c prev) ⟨[], feed, d, r, q, saved, orig, diff⟩
      (.restore trial.2)
      ⟨[], feed, [], [], q, d.reverse ++ saved, (candidate.take d.length).reverse ++ orig,
        (trial.1.take d.length).reverse ++ diff⟩ := by
  induction d generalizing r c prev saved orig diff with
  | nil =>
    have hr : r = [] := List.length_eq_zero_iff.mp hlen
    subst r
    apply prepend (by rfl)
    exact .nil ..
  | cons a d ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      have tail := ih r (a :: saved) (prev :: orig) ((subBit c prev a).1 :: diff)
        (subBit c prev a).2 b (Nat.succ.inj hlen)
      have run := (forwardBit feed q d r saved orig diff c prev a b).trans tail
      dsimp only at run ⊢
      simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm, List.cons_append, subScan, scan, List.take_succ_cons, List.reverse_cons,
        List.append_assoc, List.nil_append] using run

/-- A full forward pass saves the three reversed low words and branches on
the same final borrow as subtraction of the zero-extended divisor. -/
theorem forwardRun (feed q d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    let cand := b :: r
    let tr := subScan false cand (d ++ [false])
    Run (5 * d.length + 1) (.forward false b) ⟨[], feed, d, r, q, [], [], []⟩
      (.restore tr.2)
      ⟨[], feed, [], [], q, d.reverse, (cand.take d.length).reverse, (tr.1.take d.length).reverse⟩ := by
  simpa only [List.append_nil] using forwardAux feed q d r [] [] [] false b hlen

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeDivisionInit
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

theorem reverseInputRun (x feed d : List Bool) :
    Run (2 * x.length + 1) .reverseInput ⟨x, feed, d, [], [], [], [], []⟩
      (.init false) ⟨[], x.reverse ++ feed, d, [], [], [], [], []⟩ := by
  induction x generalizing feed with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 2 * xs.length + 2 + 1 = (2 * xs.length + 1 + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc] using ih (b :: feed)

theorem saveInitRun (flag : Bool) (feed d rem saved : List Bool) :
    Run (3 * d.length + 1) (.init flag) ⟨[], feed, d, rem, [], saved, [], []⟩
      (.restoreInit (flag || d.any id))
      ⟨[], feed, [], List.replicate d.length false ++ rem, [], d.reverse ++ saved, [], []⟩ := by
  induction d generalizing flag rem saved with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.any_nil,
      Bool.or_false, List.replicate_zero, List.nil_append, List.reverse_nil]
    apply prepend (by rfl)
    exact .nil ..
  | cons b ds ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 3 * ds.length + 3 + 1 = ((3 * ds.length + 1 + 1) + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.any_cons, Bool.or_assoc, List.append_assoc, List.replicate_succ']
      using ih (flag || b) (false :: rem) (b :: saved)

theorem restoreInitRun (flag : Bool) (feed d rem saved : List Bool) :
    Run (2 * saved.length + 1) (.restoreInit flag) ⟨[], feed, d, rem, [], saved, [], []⟩
      (if flag then .outer else .clearRemainder) ⟨[], feed, saved.reverse ++ d, rem, [], [], [], []⟩ := by
  induction saved generalizing d with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b ds ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 2 * ds.length + 2 + 1 = (2 * ds.length + 1 + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc] using ih (b :: d)

/-- The initial scans detect a zero divisor at every width, including zero.
They consume the dividend stack, restore the divisor, and prepare a zero
remainder of exactly the divisor's width. -/
theorem initRun (x d : List Bool) :
    Run (2 * x.length + 5 * d.length + 3) .reverseInput ⟨x, [], d, [], [], [], [], []⟩
      (if d.any id then .outer else .clearRemainder)
      ⟨[], x.reverse, d, List.replicate d.length false, [], [], [], []⟩ := by
  have h₁ := reverseInputRun x [] d
  have h₂ := saveInitRun false x.reverse d [] []
  have h₃ := restoreInitRun (d.any id) x.reverse [] (List.replicate d.length false) d.reverse
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse, Bool.false_or] at h₁ h₂ h₃
  convert (h₁.trans h₂).trans h₃ using 1
  omega

theorem clearRemainderRun (feed d rem : List Bool) :
    Run (rem.length + 1) .clearRemainder ⟨[], feed, d, rem, [], [], [], []⟩
      .zeroLoop ⟨[], feed, d, [], [], [], [], []⟩ := by
  induction rem with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b rs ih =>
    apply prepend (by rfl)
    exact ih

theorem zeroLoopRun (feed d rem quot : List Bool) :
    Run (3 * feed.length + 1) .zeroLoop ⟨[], feed, d, rem, quot, [], [], []⟩
      .done ⟨[], [], d, feed.reverse ++ rem, List.replicate feed.length false ++ quot, [], [], []⟩ := by
  induction feed generalizing rem quot with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 3 * bs.length + 3 + 1 = ((3 * bs.length + 1 + 1) + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc, List.replicate_succ'] using ih (b :: rem) (false :: quot)

/-- After zero-divisor detection the machine returns an all-zero quotient
and the original dividend as remainder, both at the dividend's width. -/
theorem zeroRun (x d : List Bool) :
    Run (d.length + 3 * x.length + 2) .clearRemainder
      ⟨[], x.reverse, d, List.replicate d.length false, [], [], [], []⟩
      .done ⟨[], [], d, x, List.replicate x.length false, [], [], []⟩ := by
  have h₁ := clearRemainderRun x.reverse d (List.replicate d.length false)
  have h₂ := zeroLoopRun x.reverse d [] []
  simp only [List.length_replicate, List.length_reverse, List.reverse_reverse,
    List.append_nil] at h₁ h₂
  convert h₁.trans h₂ using 1
  omega

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeDivisionRestore
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

theorem restoreAux (feed q ds os ts d r : List Bool) (borrow : Bool)
    (ho : os.length = ds.length) (ht : ts.length = ds.length) :
    Run (5 * ds.length + 1) (.restore borrow) ⟨[], feed, d, r, q, ds, os, ts⟩
      (.digit borrow) ⟨[], feed, ds.reverse ++ d,
        (if borrow then os else ts).reverse ++ r, q, [], [], []⟩ := by
  induction ds generalizing os ts d r with
  | nil =>
    have hos : os = [] := List.length_eq_zero_iff.mp ho
    have hts : ts = [] := List.length_eq_zero_iff.mp ht
    subst os ts
    simp only [ite_self, List.reverse_nil, List.nil_append]
    exact prepend rfl (.nil ..)
  | cons b bs ih =>
    cases os with
    | nil => simp at ho
    | cons a «as» =>
      cases ts with
      | nil => simp at ht
      | cons c cs =>
        have tail := ih «as» cs (b :: d) ((if borrow then a else c) :: r)
          (Nat.succ.inj ho) (Nat.succ.inj ht)
        have selected : (if borrow then a :: «as» else c :: cs) =
            (if borrow then a else c) :: (if borrow then «as» else cs) := by cases borrow <;> rfl
        simp only [selected, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.length_cons, Nat.mul_succ]
        exact prepend rfl (prepend rfl (prepend rfl (prepend rfl (prepend rfl tail))))

/-- Restore the divisor and select the low word of the old or trial
remainder. The final empty pop transfers control to the quotient digit. -/
theorem restoreRun (feed q d original diff : List Bool) (borrow : Bool)
    (h₁ : original.length = d.length) (h₂ : diff.length = d.length) :
    Run (5 * d.length + 1) (.restore borrow)
      ⟨[], feed, [], [], q, d.reverse, original.reverse, diff.reverse⟩
      (.digit borrow) ⟨[], feed, d, if borrow then original else diff, q, [], [], []⟩ := by
  have h := restoreAux feed q d.reverse original.reverse diff.reverse [] [] borrow
    (by simpa using h₁) (by simpa using h₂)
  cases borrow <;> simpa using h

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeDivision
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

theorem divideStep_length (d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    (divideStep d b r).2.length = d.length := by
  have hx : (b :: r).length = (d ++ [false]).length := by simp [hlen]
  unfold divideStep
  dsimp only
  split <;> simp [length_subScan hx, hlen]

/-- One complete quotient-digit loop, including the shift, subtraction and
the restoration of the divisor and selected remainder. -/
theorem digitRun (feed q d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    let t := divideStep d b r
    Run (10 * d.length + 4) .outer ⟨[], b :: feed, d, r, q, [], [], []⟩
      .outer ⟨[], feed, d, t.2, t.1 :: q, [], [], []⟩ := by
  let candidate := b :: r
  let trial := subScan false candidate (d ++ [false])
  let orig := candidate.take d.length
  let diff := trial.1.take d.length
  let selected := if trial.2 then orig else diff
  have hx : candidate.length = (d ++ [false]).length := by simp [candidate, hlen]
  have ho : orig.length = d.length := by simp [orig, candidate, hlen]
  have ht : diff.length = d.length := by simp [diff, trial, length_subScan hx, candidate, hlen]
  have hstep : divideStep d b r = (!trial.2, selected) := by
    unfold divideStep
    change (if trial.2 then (false, orig) else (true, diff)) = _
    dsimp only [selected]
    cases trial.2 <;> rfl
  have hfinish : Run 1 (.digit trial.2) ⟨[],feed,d,selected,q,[],[],[]⟩
      .outer ⟨[],feed,d,selected,(!trial.2)::q,[],[],[]⟩ :=
    prepend rfl (.nil ..)
  have hbody := ((forwardRun feed q d r b hlen).trans
    (restoreRun feed q d orig diff trial.2 ho ht)).trans hfinish
  dsimp only
  rw [hstep, show 10 * d.length + 4 = ((5*d.length + 1) + (5*d.length + 1) + 1) + 1 by omega]
  exact prepend rfl hbody

def divideFeed (d : List Bool) : List Bool → List Bool → List Bool → List Bool × List Bool
  | [], q, r => (q, r)
  | b :: feed, q, r =>
    let t := divideStep d b r
    divideFeed d feed (t.1 :: q) t.2

theorem divideFeed_reverse (d x feed : List Bool) :
    divideFeed d (x.reverse ++ feed) [] (List.replicate d.length false) =
      divideFeed d feed (dividePass d x).1 (dividePass d x).2 := by
  induction x generalizing feed with
  | nil => rfl
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, dividePass, divideFeed]
      using ih (b :: feed)

theorem outerRun (feed q d r : List Bool) (hlen : r.length = d.length) :
    let out := divideFeed d feed q r
    Run (feed.length * (10*d.length+4) + 1) .outer ⟨[],feed,d,r,q,[],[],[]⟩
      .done ⟨[],[],d,out.2,out.1,[],[],[]⟩ := by
  induction feed generalizing q r with
  | nil =>
    simp only [divideFeed, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact prepend rfl (.nil ..)
  | cons b feed ih =>
    let t := divideStep d b r
    have hr := ih (t.1 :: q) t.2 (divideStep_length d r b hlen)
    have h := (digitRun feed q d r b hlen).trans hr
    simpa only [t, divideFeed, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_left_comm,
      Nat.add_assoc, Nat.add_comm] using h

/-- Exact running time of the restoring word macro. -/
def ticks (x d : List Bool) : ℕ :=
  2 * x.length + 5 * d.length + 3 +
    if d.any id then x.length * (10 * d.length + 4) + 1 else d.length + 3 * x.length + 2

theorem divideRun (x d : List Bool) :
    let out := divideWords x d
    Run (ticks x d) .reverseInput ⟨x,[],d,[],[],[],[],[]⟩
      .done ⟨[],[],d,out.2,out.1,[],[],[]⟩ := by
  have hi := initRun x d
  cases hz : d.any id with
  | false =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hi
    simpa only [divideWords, ticks, hz, Bool.false_eq_true, ↓reduceIte] using
      hi.trans (zeroRun x d)
  | true =>
    simp only [hz, ↓reduceIte] at hi
    have ho := outerRun x.reverse [] d
      (List.replicate d.length false) (by simp)
    have he := divideFeed_reverse d x []
    simp only [List.append_nil, divideFeed] at he
    simp only [he, List.length_reverse] at ho
    simpa only [divideWords, ticks, hz, ↓reduceIte] using hi.trans ho

theorem ticks_le {x d : List Bool} (hlen : x.length = d.length) :
    ticks x d ≤ 12 * (x.length + 1)^2 := by
  unfold ticks
  rw [← hlen]
  split <;> ring_nf <;> omega

open BurstRAM PrivateRAM in
/-- Both RAM opcode results in little-endian bit-stack format. The same fixed
program table applies to every word width. -/
theorem divideWordRun {w : ℕ} (x d : Word w) :
    Run (ticks (wordBits x) (wordBits d)) .reverseInput
      ⟨wordBits x,[],wordBits d,[],[],[],[],[]⟩ .done
      ⟨[],[],wordBits d,wordBits (BinaryOp.mod.eval x d),wordBits (BinaryOp.div.eval x d),[],[],[]⟩ := by
  simpa only [divideWords_wordBits] using divideRun (wordBits x) (wordBits d)

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortGatherWord
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

/-- Gather ports for the record block, unary offset and width, reversible width counter,
skipped and selected buffers and output. -/
inductive Port where
  | block | offset | width | widthBack | saved | recordBack | output
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

namespace WordMove

/-- The word mover's source block, reversible width tally and reverse destination buffer. -/
inductive Port where
  | block | width | widthBack | dest
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control for moving a fixed-width word bit by bit, saving width markers, then restoring the
width tally. -/
inductive Phase where
  | tick | read | save (b : Bool) | mark | rewind | put | done | reject
  deriving DecidableEq, Fintype

/-- Use one width marker per bit moved from the block to the destination and restore all
markers at the end of the word. -/
def code : StackCode Port Phase
  | .tick => .pop .width fun m => m.elim .rewind fun _ => .read
  | .read => .pop .block fun b => b.elim .reject .save
  | .save b => .push .dest b .mark
  | .mark => .push .widthBack true .tick
  | .rewind => .pop .widthBack fun m => m.elim .done fun _ => .put
  | .put => .push .width true .rewind
  | .done => .halt true
  | .reject => .halt false

def bank (block width back dest : List Bool) : Stacks Port
  | .block => block
  | .width => width
  | .widthBack => back
  | .dest => dest

end WordMove

/-- Distinguish a word from a skipped record from one belonging to the selected record. -/
inductive Buffer where
  | skipped | selected
  deriving DecidableEq

/-- Use the saved-prefix port for skipped words and the selected-record reverse buffer for
selected words. -/
def Buffer.dest : Buffer → Port
  | .skipped => .saved
  | .selected => .recordBack

def wordPorts (b : Buffer) : WordMove.Port → Port
  | .block => .block
  | .width => .width
  | .widthBack => .widthBack
  | .dest => b.dest

/-- Move one width-delimited word from the current block to the named reverse buffer. -/
def word (b : Buffer) : FiniteRoutine Port :=
  .ofStackCode WordMove.code (wordPorts b) .tick fun q => decide (q = .done)

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortGatherScan
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

open Routine

def words (b : Buffer) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | n+1 => (word b).followedBy (words b n)

/-- Place the block, skipped prefix, selected record and output on their gather ports with
unary offset and width counters and empty width scratch. -/
def store (w i : ℕ) (block saved selected out : List Bool) : Stacks Port
  | .block => block
  | .offset => List.replicate i true
  | .width => List.replicate w true
  | .widthBack => []
  | .saved => saved
  | .recordBack => selected
  | .output => out

/-- The skipped prefix is saved bit-for-bit on a single reverse buffer. -/
def skip : FiniteRoutine Port := .ofRoutine
  (popLoop Port.offset (fun _ => true) (halt false) (words .skipped 5).body)

/-- The selected record moves to its own reverse buffer, separate from the prefix. -/
def select : FiniteRoutine Port := words .selected 5

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordShift
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape BurstRAM

/-- The entry port depends on the operation, so a left shift can first reverse
its input onto the data stack. -/
def input (left : Bool) (amount data : List Bool) : Stacks Reg :=
  if left then store amount [] data [] [] else store amount data [] [] []

/-- Returned stack layout for a variable shift. Left shifts place the final word on the
temporary port, and right shifts place it on the output port. -/
def output (left : Bool) (bits : List Bool) : Stacks Reg :=
  if left then store [] [] bits [] [] else store [] [] [] bits []

/-- The data prefix is dropped one bit at a time. The padding is limited by
the number of bits actually removed. -/
theorem loop_run (left : Bool) (a d o : List Bool) :
    ∃ k ≤ (d.length + 1) * (5 * (a.length + 1) + 12) + 4 * d.length + 3,
      StackRuns (code left) k .loop (store a d [] o []) .finish
        (store [] [] [] (d.drop (value a) ++ (List.replicate (min (value a) d.length) false ++ o)) []) := by
  induction d generalizing a o with
  | nil =>
    refine ⟨(a.length + 1) + 1, by simp; omega, ?_⟩
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    simpa using discard_run left a [] [] o []
  | cons b d ih =>
    obtain ⟨kb, hkb, run⟩ := borrow_run left b a d [] o
    by_cases hz : value a = 0
    · simp only [hz, ↓reduceIte] at run
      have hr := reverseData_run left [] (b :: d) [] o []
      have ht := restoreData_run left [] [] (b :: d).reverse o []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hr ht
      let m := 2 * (b :: d).length + 1
      have hcopy : StackRuns (code left) ((m + m) + 1) (.zero b) (store [] d [] o [])
          .finish (store [] [] [] ((b :: d) ++ o) []) := by
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
        exact hr.trans ht
      refine ⟨(kb + ((m + m) + 1)) + 1, ?_, ?_⟩
      · simp only [m, List.length_cons]
        rw [Nat.succ_mul (d.length + 1)]
        omega
      · simp only [hz, Nat.zero_min, List.replicate_zero, List.nil_append, List.drop_zero]
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
        exact run.trans hcopy
    · simp only [hz, ↓reduceIte] at run
      obtain ⟨a', hlen, hval, hrun⟩ := run
      obtain ⟨kt, hkt, htail⟩ := ih a' (false :: o)
      rw [hlen] at hkt
      have hc : StackRuns (code left) (kt + 1) .consume (store a' d [] o []) .finish
          (store [] [] [] (d.drop (value a') ++
            (List.replicate (min (value a') d.length) false ++ false :: o)) []) := by
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
        exact htail
      refine ⟨(kb + (kt + 1)) + 1, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [Nat.succ_mul (d.length + 1)]
        omega
      · have he : value a = value a' + 1 := by omega
        simp only [he, List.drop_succ_cons, List.length_cons, Nat.succ_min_succ,
          List.replicate_succ', List.append_assoc, List.singleton_append]
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
        exact hrun.trans hc

theorem start_run (left : Bool) (a x : List Bool) :
    ∃ k ≤ 2 * x.length + 2, StackRuns (code left) k .start (input left a x) .loop
      (store a (if left then x.reverse else x) [] [] []) := by
  cases left with
  | false =>
    exact ⟨1, by omega, .cons (.goto rfl) (.nil ..)⟩
  | true =>
    refine ⟨(2 * x.length + 1) + 1, by omega, .cons (.goto rfl) ?_⟩
    simpa [input] using prepare_run true a [] x [] []

theorem finish_run (left : Bool) (y : List Bool) :
    ∃ k ≤ 2 * y.length + 2, StackRuns (code left) k .finish (store [] [] [] y []) .done
      (output left (if left then y.reverse else y)) := by
  cases left with
  | false =>
    exact ⟨1, by omega, .cons (.goto rfl) (.nil ..)⟩
  | true =>
    refine ⟨(2 * y.length + 1) + 1, by omega, .cons (.goto rfl) ?_⟩
    simpa [output] using reverseOut_run true [] [] [] y []

/-- Both variable-shift opcodes have a width-independent control and five
stacks. The instruction bound is quadratic in the width, for every amount. -/
theorem shift_run {w : ℕ} (left : Bool) (x y : Word w) :
    ∃ k ≤ 40 * (w + 1) ^ 2, StackRuns (code left) k .start (input left (wordBits y) (wordBits x))
      .done (output left (wordBits ((if left then PrivateRAM.BinaryOp.shiftLeft else
        PrivateRAM.BinaryOp.shiftRight).eval x y))) := by
  let z := if left then (wordBits x).reverse else wordBits x
  let u := z.drop y.val ++ List.replicate (min y.val z.length) false
  have hz : z.length = w := by cases left <;> simp [z]
  have hu : u.length = w := by
    simp only [u, List.length_append, List.length_drop, List.length_replicate, hz]
    omega
  obtain ⟨ka, ha, hstart⟩ := start_run left (wordBits y) (wordBits x)
  obtain ⟨kb, hb, hcore⟩ := loop_run left (wordBits y) z []
  obtain ⟨kc, hc, hend⟩ := finish_run left u
  rw [length_wordBits] at ha
  rw [hz, length_wordBits] at hb
  rw [hu] at hc
  refine ⟨ka + kb + kc, by nlinarith, ?_⟩
  have core : StackRuns (code left) kb .loop (store (wordBits y) z [] [] []) .finish
      (store [] [] [] u []) := by simpa only [value_wordBits, List.append_nil, u] using hcore
  rw [← result_wordBits]
  simpa only [result, value_wordBits] using (hstart.trans core).trans hend

end TapeWord.Shift

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOffsetsCode
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOffsets

open BurstRAM UnaryWord TapeWord

/-- Stacks for the unary row width, binary row index, unary row index, temporary bits and
continuation flag. -/
inductive Port | width | index | unary | tmp | again
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control for initializing the binary index from the width, advancing binary and unary row
counts, and recording overflow at the final row. -/
inductive Phase
  | init | zeroBit | saveWidth | restoreWidth | widthMark | start
  | add (carry : Bool) | emit (b carry : Bool)
  | restore (overflow : Bool) | put (b overflow : Bool)
  | next (overflow : Bool) | flag (overflow : Bool)
  | clearIndex | clearUnary | done
  deriving DecidableEq, Fintype

/-- Build a width-sized zero index and execute a carry-propagating row increment while
maintaining its unary copy. -/
def code : StackCode Port Phase
  | .init => .pop .width fun b => b.elim .restoreWidth (fun _ => .zeroBit)
  | .zeroBit => .push .index false .saveWidth
  | .saveWidth => .push .tmp true .init
  | .restoreWidth => .pop .tmp fun b => b.elim .start (fun _ => .widthMark)
  | .widthMark => .push .width true .restoreWidth
  | .start => .push .again true .done
  | .add carry => .pop .index fun b =>
      b.elim (.restore carry) (fun bit => .emit (bit ^^ carry) (bit && carry))
  | .emit b c => .push .tmp b (.add c)
  | .restore ov => .pop .tmp fun b => b.elim (.next ov) (fun bit => .put bit ov)
  | .put b ov => .push .index b (.restore ov)
  | .next ov => .push .unary true (.flag ov)
  | .flag ov => .push .again (!ov) .done
  | .clearIndex => .pop .index fun b => b.elim .clearUnary (fun _ => .clearIndex)
  | .clearUnary => .pop .unary fun b => b.elim .done (fun _ => .clearUnary)
  | .done => .halt true

/-- Install the width, binary index, unary index, scratch and continuation bit lists on the
row-counter ports. -/
def store (w x u tmp again : List Bool) : Stacks Port
  | .width => w
  | .index => x
  | .unary => u
  | .tmp => tmp
  | .again => again

/-- Unary encoding of a natural number as that many true bits. -/
abbrev ones (n : ℕ) := List.replicate n true
abbrev zeros (n : ℕ) := List.replicate n false

end RAMTape.SortOffsets

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOffsets
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOffsets

open BurstRAM UnaryWord TapeWord

variable {K : Type}

/-- Only the row width is occupied between successive traversals. -/
def idle (data : Stacks K) (h : ℕ) : Stacks (K ⊕ Port) :=
  Sum.elim data (store (ones h) [] [] [] [])

def row (data : Stacks K) (h i : ℕ) (flag : List Bool) : Stacks (K ⊕ Port) :=
  Sum.elim data (store (ones h) (wordBits (Fin.ofNat (2^h) i)) (ones i) [] flag)

/-- The callback's ports at a physical row. The temporary and loop-flag stacks are empty. -/
def visit (data : Stacks K) {h : ℕ} (i : Fin (2^h)) : Stacks (K ⊕ Port) :=
  Sum.elim data (store (ones h) (wordBits i) (ones i.val) [] [])

def part (q : Phase) : FiniteRoutine (K ⊕ Port) :=
  FiniteRoutine.ofStackCode code Sum.inr q (· == .done)

def loop (body : FiniteRoutine (K ⊕ Port)) : FiniteRoutine (K ⊕ Port) :=
  FiniteRoutine.ofRoutine (Routine.popLoop (.inr Port.again) id Routine.ret
    (body.followedBy (part (.add true))).body)

/-- Fixed control independent of the input width, row count, and record size. -/
def routine (body : FiniteRoutine (K ⊕ Port)) : FiniteRoutine (K ⊕ Port) :=
  ((part .init).followedBy (loop body)).followedBy (part .clearIndex)

variable [DecidableEq K]

end RAMTape.SortOffsets

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortSchedule
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort Routine

/-- Unary loop counters and scratch stack for the phase and descending-stride loops of bitonic
sorting. -/
inductive Control | remaining | phase | stride | tmp
  deriving DecidableEq

instance : Fintype Control := derive_fintype% _

/-- Sorting schedule registers formed from the loop-control stacks and the caller's layer
registers. -/
abbrev Port (K : Type) := Control ⊕ K

/-- Initialize the remaining, phase, and stride stacks with unary marks, clear the temporary
stack, and retain the caller's data. -/
def bank {K : Type} (s : Stacks K) (left a j : ℕ) : Stacks (Port K)
  | .inl .remaining => List.replicate left true
  | .inl .phase => List.replicate a true
  | .inl .stride => List.replicate j true
  | .inl .tmp => []
  | .inr k => s k

variable {K : Type} [DecidableEq K]

def copyPhase : FiniteRoutine (Port K) :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd Control.phase .stride .tmp)).onPorts Sum.inl

variable (layer : FiniteRoutine (Port K))

def eachStride : FiniteRoutine (Port K) :=
  .ofRoutine (popLoop (.inl .stride) (fun _ => true) (halt false) layer.body)

def phaseBody : FiniteRoutine (Port K) :=
  ((FiniteRoutine.ofRoutine (push (Sum.inl Control.phase) true)).followedBy copyPhase).followedBy (eachStride layer)

/-- The stage counter lives on four bit stacks. Only the finite layer
control is incorporated into the surrounding transition table. -/
def program : FiniteRoutine (Port K) :=
  .ofRoutine (popLoop (.inl .remaining) (fun _ => true) (halt false) (phaseBody layer).body)

variable {X : Type*} {b : ℕ} (view : X → Stacks K) (next : X → Stage b → X) (limit : ℕ)

/-- A bounded execution of each callback on the successive actual buffers.
This version permits callbacks whose run depends on having the appropriate
send and receive blocks at the front of the stream. -/
inductive Visits {b : ℕ} (layer : FiniteRoutine (Port K)) (limit : ℕ) :
    List (Stage b) → Stacks K → Stacks K → Prop
  | nil (x) : Visits layer limit [] x x
  | cons {s ss x y z t} (ht : t ≤ limit)
      (run : layer.Runs t (bank x (b-s.phase) s.phase s.stride) (bank y (b-s.phase) s.phase s.stride))
      (rest : Visits layer limit ss y z) : Visits layer limit (s::ss) x z

/-- The unvisited phase suffix after finishing phase `a`. -/
def future (b a : ℕ) : (k : ℕ) → a+k ≤ b → List (Stage b)
  | 0, _ => []
  | k+1, h =>
    strides b (a+1) (by omega) (a+1) le_rfl ++ future b (a+1) k (by omega)

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.EvaluatorInputBank
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator.InputBank

open RAMTape

def tagged : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagged bs

/-- A self-delimiting raw input field. -/
def fieldBits (bs : List Bool) : List Bool := tagged bs.reverse

theorem length_tagged (bs : List Bool) : (tagged bs).length = 2*bs.length+1 := by
  induction bs <;> simp [tagged, *]
  omega

theorem length_fieldBits (bs : List Bool) : (fieldBits bs).length = 2*bs.length+1 := by
  simp [fieldBits, length_tagged]

/-- Finite control for reading tagged input fields and pushing each payload bit onto its named
stack. -/
inductive Phase where
  | tag | bit | push (b : Bool) | reject
  deriving DecidableEq, Fintype

/-- Port `none` contains the raw input. All output ports have the form
`some k`, so reading a field never overwrites an unread input bit. -/
def readField {K : Type} (k : K) : Routine (Option K) Phase where
  entry := .tag
  code
    | .tag => .pop none fun b ↦ match b with
      | none => some .reject | some false => none | some true => some .bit
    | .bit => .pop none fun b ↦ some (b.elim .reject .push)
    | .push b => .push (some k) b (some .tag)
    | .reject => .halt false

/-- Place the raw stream on the input stack and a bank on the output stacks. -/
def frame {K : Type} (raw : List Bool) (bank : Stacks K) : Stacks (Option K)
  | none => raw
  | some k => bank k

variable {K : Type} [DecidableEq K]

end Evaluator.InputBank

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerDispatch
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerDispatch

/-- Unary block-width and stride exponents together with the scratch stack used to compare and
restore them before layer dispatch. -/
inductive Port where
  | width | stride | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

inductive Phase where
  | start | scanWidth | scanStride | save | undoWidth
  | restore (cross : Bool) | putWidth (cross : Bool) | putStride (cross : Bool)
  | report (cross : Bool) | done
  deriving DecidableEq, Fintype

def code : StackCode Port Phase
  | .start => .push .tmp false .scanWidth
  | .scanWidth => .pop .width fun b => b.elim (.restore true) (fun _ => .scanStride)
  | .scanStride => .pop .stride fun b => b.elim .undoWidth (fun _ => .save)
  | .save => .push .tmp true .scanWidth
  | .undoWidth => .push .width true (.restore false)
  | .restore b => .pop .tmp fun mark => if mark = some true then .putWidth b else .report b
  | .putWidth b => .push .width true (.putStride b)
  | .putStride b => .push .stride true (.restore b)
  | .report b => .push .tmp b .done
  | .done => .halt true

abbrev marks (n : ℕ) := List.replicate n true

def bank (width stride tmp : List Bool) : Stacks Port
  | .width => width
  | .stride => stride
  | .tmp => tmp

variable {K : Type}

def test (ports : Port → K) : FiniteRoutine K :=
  FiniteRoutine.ofStackCode code ports .start (· == .done)

def branch (tmp : K) (cross sameSite : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popCase tmp (Routine.halt false) sameSite.body cross.body)

/-- The branch callback receives the full caller store, with both exponents
and the previous contents of the temporary stack restored. -/
def routine (ports : Port → K) (cross sameSite : FiniteRoutine K) : FiniteRoutine K :=
  (test ports).followedBy (branch (ports .tmp) cross sameSite)

variable [DecidableEq K]

end RAMTape.SortLayerDispatch

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateCleanup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCleanup

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {k : ℕ} {K L R : Type}

/-- The number of pops and the final return, including one empty pop at every private port. -/
def steps [Fintype K] (s : Stacks K) : ℕ := (∑ i, (s i).length) + Fintype.card K + 1

/-- Choose a fixed order for any finite set of private port names. -/
noncomputable def all (K : Type) [Fintype K] : FiniteRoutine K :=
  cleanup (List.ofFn (Fintype.equivFin K).symm)

end TeamPrivateCleanup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSuccessorCap
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorCap

open TapeWord BurstRAM

/-- Control states for subtracting the cap with an initial borrow, restoring both operands, and
reporting whether the cost fits. -/
inductive State where
  | left (borrow : Bool)
  | right (borrow x : Bool)
  | saveLeft (borrow x y : Bool)
  | saveRight (borrow y : Bool)
  | restore (borrow : Bool)
  | takeRight (borrow x : Bool)
  | putLeft (borrow x y : Bool)
  | putRight (borrow y : Bool)
  | done (withinCap : Bool)
  | reject
  deriving DecidableEq, Fintype

/-- The scratch ports `.tmp` and `.out` save the left and right inputs. -/
def code : StackCode ScanPort State
  | .left c => .pop .left fun b => b.elim (.restore c) (.right c)
  | .right c x => .pop .right fun b => b.elim .reject fun y => .saveLeft (subBit c x y).2 x y
  | .saveLeft c x y => .push .tmp x (.saveRight c y)
  | .saveRight c y => .push .out y (.left c)
  | .restore c => .pop .tmp fun b => b.elim (.done c) (.takeRight c)
  | .takeRight c x => .pop .out fun b => b.elim .reject (.putLeft c x)
  | .putLeft c x y => .push .left x (.putRight c y)
  | .putRight c y => .push .right y (.restore c)
  | .done _ => .halt true
  | .reject => .halt false

end RAMTape.SuccessorCap

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.EvaluatorRadixDivision
section

namespace OAI
namespace Computability
namespace VPVNP

namespace EvaluatorRadixDivision

open RAMTape TapeWord

/-- The control consumes the source in head order, pushing onto the destination. -/
def reverseOnto {K : Type} (src dst : K) : FiniteRoutine K :=
  .ofRoutine (Routine.popLoop src (fun _ => true) (Routine.push dst false) (Routine.push dst true))

theorem reverseOnto_runs {K : Type} [DecidableEq K] {src dst : K} (hne : src ≠ dst)
    (s u : Stacks K) (hs : u src = []) (hd : u dst = (s src).reverse ++ s dst)
    (hframe : ∀ k, k ≠ src → k ≠ dst → u k = s k) :
    (reverseOnto src dst).Runs (2 * (s src).length + 1) s u := by
  generalize hx : s src = xs at *
  induction xs generalizing s with
  | nil =>
    have hu : u = s := by
      funext k
      by_cases h : k = src
      · subst k; exact hs.trans hx.symm
      by_cases h' : k = dst
      · subst k; simpa using hd
      exact hframe k h h'
    rw [hu]
    exact Routine.Runs.popLoop_empty src (fun _ => true) (Routine.push dst false) (Routine.push dst true) hx
  | cons b xs ih =>
    let a := Function.update s src xs
    let v := Function.update a dst (b :: s dst)
    have va : v src = xs := by simp [v, a, hne]
    have ad : a dst = s dst := Function.update_of_ne hne.symm ..
    have hpush : (Routine.push dst b).Runs 1 a v := by
      simpa only [v, ad] using Routine.runs_push dst b a
    have hrest : (reverseOnto src dst).Runs (2 * xs.length + 1) v u := by
      apply ih v
      all_goals first
        | exact va
        | simpa [v, List.reverse_cons, List.append_assoc] using hd
        | exact fun k hk hk' => by simpa [v, a, hk, hk'] using hframe k hk hk'

    have run := Routine.Runs.popLoop_continue src (fun _ => true) (Routine.push dst false)
      (Routine.push dst true) hx rfl (by cases b <;> exact hpush) hrest
    rw [show 2 * (b :: xs).length + 1 = 1 + 1 + (2 * xs.length + 1) by
      simp only [List.length_cons]; omega]
    exact run

/-- A fixed number of base-`Q` digits, ordered from the most to the least
significant, as in the Frobenius evaluator. -/
def radixDigits (Q : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, e => radixDigits Q k (e / Q) ++ [e % Q]

/-- Fixed-width little-endian encoding of each digit, concatenated without
separators. A reader knows the field width from the divisor. -/
def encodedDigits (w Q rounds e : ℕ) :=
  (radixDigits Q rounds e).flatMap (PrimedCounter.digits w)

@[simp] theorem encodedDigits_length (w Q rounds e : ℕ) :
    (encodedDigits w Q rounds e).length = rounds * w := by
  induction rounds generalizing e with
  | zero => simp [encodedDigits, radixDigits]
  | succ k ih =>
    simp only [encodedDigits, radixDigits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, PrimedCounter.digits, BurstRAM.length_wordBits]
    rw [← encodedDigits, ih, Nat.succ_mul]

end EvaluatorRadixDivision

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeStepWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP BurstRAM RAMTape

variable {K : Type} [DecidableEq K] {w : ℕ}

/-- The successor of a RAM word, including wraparound at the top address. -/
def next (a : Word w) : Word w := Fin.ofNat (2^w) (a.val+1)

def scan : Routine Bool (Bool ⊕ (Bool × Bool)) where
  entry := .inl true
  code
    | .inl carry => .pop false fun b => b.map fun d => .inr (d ^^ carry, d && carry)
    | .inr (bit, carry) => .push true bit (some (.inl carry))

def bank (word tmp : List Bool) : Stacks Bool
  | false => word
  | true => tmp

def small : FiniteRoutine Bool :=
  (FiniteRoutine.ofRoutine scan).followedBy (EvaluatorRadixDivision.reverseOnto true false)

def counters (word tmp : K) : Bool → K
  | false => word
  | true => tmp

/-- Scan a word with one carry bit and reverse the result back onto its original stack. -/
def increment (word tmp : K) : FiniteRoutine K := small.onPorts (counters word tmp)

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.AffinePinIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace AffinePin.Index

open RAMTape EvaluatorRadixDivision

/-- The binary input, reversed bit stream, unary output, and scratch stacks for decoding a
coordinate index. -/
inductive Port where | bits | high | index | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Initialize the index decoder with the supplied bit streams, a unary index tally, and empty
scratch. -/
def bank (bits high : List Bool) (index : ℕ) : Stacks Port
  | .bits => bits | .high => high | .index => List.replicate index true | .tmp => []

def unaryPorts : SortRowAddress.Unary.Port → Port
  | .bits => .high | .out => .index | .tmp => .tmp

/-- Reverse the little-endian index bits and decode them into a tally with one true marker per
unit of the index. -/
def decode : FiniteRoutine Port :=
  (reverseOnto .bits .high).followedBy (SortRowAddress.Unary.routine.onPorts unaryPorts)

/-- Tally stacks for an index, stride, and accumulated offset together with the two work stacks
for multiplication. -/
inductive OffsetPort where | index | stride | offset | outer | tmp
  deriving DecidableEq

instance : Fintype OffsetPort := derive_fintype% _

end AffinePin.Index

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortField
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

/-- Comparator ports for the two operands, the reversible width counter, saved operand bits,
staging, output block and validity flags. -/
inductive Port where
  | left | right | width | widthBack | savedLeft | savedRight | tmp | next | valid
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Bit-stack contents while a pair of records is scanned, preserved and optionally copied into
the next sorting layer. -/
structure Bank where
  /-- Unread bits of the left record stream. -/
  left : List Bool
  /-- Unread bits of the right record stream. -/
  right : List Bool
  /-- Unary markers limiting the scan of one field to one machine word. -/
  width : List Bool
  /-- Consumed width markers kept for restoring the counter after a field scan. -/
  widthBack : List Bool
  /-- Left operand bits accumulated in reverse order during comparison. -/
  savedLeft : List Bool
  /-- Right operand bits accumulated in reverse order during comparison. -/
  savedRight : List Bool
  /-- Temporary stack used to stage a selected record during the move to the next block. -/
  tmp : List Bool
  /-- Stack accumulating the selected output records for the next sorting layer. -/
  next : List Bool
  /-- Stack of Boolean comparison and format verdicts retained for the final acceptance check. -/
  valid : List Bool

/-- Interpret the named comparator bank as a stack indexed by each physical comparator port. -/
def Bank.stacks (s : Bank) : Stacks Port
  | .left => s.left
  | .right => s.right
  | .width => s.width
  | .widthBack => s.widthBack
  | .savedLeft => s.savedLeft
  | .savedRight => s.savedRight
  | .tmp => s.tmp
  | .next => s.next
  | .valid => s.valid

/-- Replace the bit stack on a single comparator port while retaining the others. -/
def Bank.update (s : Bank) (i : Port) (l : List Bool) : Bank :=
  match i with
  | .left => {s with left := l}
  | .right => {s with right := l}
  | .width => {s with width := l}
  | .widthBack => {s with widthBack := l}
  | .savedLeft => {s with savedLeft := l}
  | .savedRight => {s with savedRight := l}
  | .tmp => {s with tmp := l}
  | .next => {s with next := l}
  | .valid => {s with valid := l}

/-- Control for scanning one fixed-width field, comparing and saving its bits, and restoring
the unary width counter. -/
inductive FieldState where
  | tick (s : WordState) | readLeft (s : WordState) | readRight (s : WordState) (x : Bool)
  | saveLeft (s : WordState) (x y : Bool) | saveRight (s : WordState) (y : Bool)
  | mark (s : WordState) | rewind (s : WordState) | restore (s : WordState)
  | done (s : WordState) | reject
  deriving DecidableEq, Fintype

/-- Pop paired operand bits under the unary width counter, update their comparison summary,
save both words and restore the counter. -/
def fieldCode : StackCode Port FieldState
  | .tick s => .pop .width fun mark ↦ mark.elim (.rewind s) fun _ ↦ .readLeft s
  | .readLeft s => .pop .left fun x ↦ x.elim .reject (.readRight s)
  | .readRight s x => .pop .right fun y ↦ y.elim .reject fun b ↦ .saveLeft (s.step x b) x b
  | .saveLeft s x y => .push .savedLeft x (.saveRight s y)
  | .saveRight s y => .push .savedRight y (.mark s)
  | .mark s => .push .widthBack true (.tick s)
  | .rewind s => .pop .widthBack fun mark ↦ mark.elim (.done s) fun _ ↦ .restore s
  | .restore s => .push .width true (.rewind s)
  | .done _ => .halt true
  | .reject => .halt false

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRecordCode
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMBoundary

/-- Select either a record-equality check or a sorting comparison that retains the designated
minimum or maximum. -/
inductive Mode where
  | verify | select (keepMin : Bool)
  deriving DecidableEq, Fintype

/-- Post-comparison transfer through the saved operands, temporary staging and next-block
output, including the discard and verification cases. -/
inductive Route where
  | verifyLeft | verifyRight | discardOther (takeLeft : Bool) | saved (takeLeft : Bool) | staged
  deriving DecidableEq, Fintype

/-- The stack to drain at this cleanup or transfer step. -/
def Route.src : Route → Port
  | .verifyLeft => .savedLeft
  | .verifyRight => .savedRight
  | .discardOther left => if left then .savedRight else .savedLeft
  | .saved left => if left then .savedLeft else .savedRight
  | .staged => .tmp

/-- Destination for a moved bit, using staging and then the next block for the selected
operand. Verification and discard routes drop the bit. -/
def Route.dst : Route → Option Port
  | .saved _ => some .tmp
  | .staged => some .next
  | _ => none

/-- Control of a five-field comparator, retaining the observed fields, cleanup route and
Boolean verdict through the final return. -/
inductive State where
  | field (i : Fin 5) (info : RecordInfo) (s : FieldState)
  | clean (route : Route) (ok : Bool)
  | put (route : Route) (ok bit : Bool)
  | emit (ok : Bool)
  | done
  deriving DecidableEq, Fintype

/-- Choose the next cleanup, staging or verdict state after exhausting the current route's
source stack. -/
def Route.after (ok : Bool) : Route → State
  | .verifyLeft => .clean .verifyRight ok
  | .verifyRight | .staged => .emit ok
  | .discardOther left => .clean (.saved left) ok
  | .saved _ => .clean .staged ok

/-- Check that each scanned five-word operand is a canonical encoded record. -/
def bothCanonical (info : RecordInfo) : Bool :=
  canonical (fun i ↦ (info i).left) && canonical (fun i ↦ (info i).right)

/-- After all fields are scanned, choose the operand-transfer route and verdict for equality
checking or minimum/maximum selection. -/
def cleanup (mode : Mode) (info : RecordInfo) : State :=
  match mode with
  | .verify => .clean .verifyLeft (bothCanonical info && equalDecision info)
  | .select keepMin => .clean (.discardOther (leDecision info == keepMin)) (bothCanonical info)

def emptyInfo : RecordInfo := fun _ ↦ ⟨.zero,.zero,.eq⟩

/-- Save the observation for the completed field, then start the next field or proceed to
cleanup after field five. -/
def fieldExit (mode : Mode) (j : Fin 5) (f : RecordInfo) (s : WordState) : State :=
  let newInfo := Function.update f j (observe s)
  if h : j.val + 1 < 5 then .field ⟨j.val+1,h⟩ newInfo (.tick WordState.start)
  else cleanup mode newInfo

/-- Execute the field comparisons, drain or transfer the saved records, and emit the validity
bit for the selected mode. -/
def recordCode (mode : Mode) : StackCode Port State
  | .field j info (.done s) => .goto (fieldExit mode j info s)
  | .field j info s => (fieldCode s).rename id (.field j info)
  | .clean route ok => .pop route.src fun x ↦ x.elim (route.after ok) fun bit ↦
      if route.dst.isSome then .put route ok bit else .clean route ok
  | .put route ok bit => .push (route.dst.getD .tmp) bit (.clean route ok)
  | .emit ok => .push .valid ok .done
  | .done => .halt true

/-- Start at field zero with empty field observations and an initial word comparison state. -/
def entry : State := .field 0 emptyInfo (.tick WordState.start)

/-- Package the five-field record comparator as a returning finite routine for the chosen mode. -/
def routine (mode : Mode) : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (recordCode mode) id entry (fun s ↦ decide (s = .done))

/-- Sort two raw records and stage the requested minimum or maximum with a canonical-format
verdict. -/
def select (keepMin : Bool) : FiniteRoutine Port := routine (.select keepMin)
/-- Consume both records and emit the verdict that they are canonical and equal in all fields. -/
def verify : FiniteRoutine Port := routine .verify

/-- Validity flag for a sorting selection, requiring both operands to be canonically encoded. -/
def selectOK {w : ℕ} (a b : RawSlot w) : Bool := bothCanonical (expected a b)
/-- Validity flag for checking a transmitted copy, requiring canonical encodings and equal
words in all five fields. -/
def verifyOK {w : ℕ} (a b : RawSlot w) : Bool := selectOK a b && equalDecision (expected a b)

/-- The raw operand selected by the record order and the wire's minimum-or-maximum direction. -/
def chosen {w : ℕ} (keepMin : Bool) (a b : RawSlot w) : RawSlot w :=
  if leDecision (expected a b) == keepMin then a else b

def prefixInfo (n : ℕ) (f : RecordInfo) : RecordInfo :=
  fun i ↦ if i.val < n then f i else emptyInfo i

def position (mode : Mode) (f : RecordInfo) (n : ℕ) : State :=
  if h : n < 5 then .field ⟨n,h⟩ (prefixInfo n f) (.tick WordState.start) else cleanup mode f

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortCompare
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open RAMBoundary

def pair (s : Stacks Port) (src dst : Port) (x y : List Bool) : Stacks Port :=
  Function.update (Function.update s src x) dst y

/-- Isolate two records, leaving the supplied tails and destination history
untouched until they are needed. -/
def ready {w : ℕ} (a b : RawSlot w) (s : Bank) : Bank :=
  {s with left := Boundary.recordBytes a ++ s.left, right := Boundary.recordBytes b ++ s.right,
          width := List.replicate w true, widthBack := [], savedLeft := [], savedRight := [], tmp := []}

/-- A clean return bank with the new validity bit. The caller may latch
this bit or reject as soon as it is false. -/
def returned (w : ℕ) (s : Bank) (ok : Bool) (bytes : List Bool) : Bank :=
  {s with width := List.replicate w true, widthBack := [], savedLeft := [], savedRight := [], tmp := [],
          next := bytes ++ s.next, valid := ok :: s.valid}

def saved {w : ℕ} (a b : RawSlot w) (s : Bank) : Bank :=
  {s with width := List.replicate w true, widthBack := [], savedLeft := (Boundary.recordBytes a).reverse,
          savedRight := (Boundary.recordBytes b).reverse, tmp := []}

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackDivision
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
namespace Procedure
variable {α β : Type} {ea : α→List Bool} {eb : β→List Bool}
    {c : α→Bool} {f g : α→β}
noncomputable def conditional (test : Procedure ea boolCode c)
    (yes : Procedure ea eb f) (no : Procedure ea eb g) :
    Procedure ea eb (fun x=>if c x then f x else g x) :=
  (choose no yes).comp (test.pair (identity ea))

noncomputable def binaryZero : Procedure Nat.bits boolCode (fun n=>decide (n=0)) :=
  (isEmpty.precompose Nat.bits).congrFun (by
    intro n
    by_cases hn : n=0
    · subst n;rfl
    · have hh : n.bits≠[]:=by
        intro h
        have hy:=binaryValue_bits n
        rw [h] at hy
        exact hn hy.symm
      simp [hh,hn])
end Procedure

namespace Procedure

end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.BorderVNP.TeamGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuard

open VPVNP.RAMTape TeamStack VPVNP.UniversalMachine StackCompiler

variable {K L Q R : Type*} [DecidableEq K] [DecidableEq L]

/-- Before each instruction, a fresh state pops a single tick from the budget. -/
inductive Phase (Q : Type*) where
  | check (q : Q)
  | execute (q : Q)
  | timeout
  deriving Fintype

/-- The validator can only access its own ports, independently of the dedicated fuel stack. -/
def code (src : StackCode K Q) : StackCode (K ⊕ Unit) (Phase Q)
  | .check q => .pop (.inr ()) fun b => if b.isSome then .execute q else .timeout
  | .execute q => (src q).rename Sum.inl Phase.check
  | .timeout => .halt false

/-- Timeouts and clock checks have zero sign bit. -/
def negative (neg : Q → Bool) : Phase Q → Bool
  | .execute q => neg q
  | _ => false

/-- The clock stack is disjoint from the original data, including the input. -/
def bank (s : Stacks K) (fuel : ℕ) : Stacks (K ⊕ Unit) :=
  Sum.elim s fun _ => List.replicate fuel true

omit [DecidableEq K] in
@[simp] theorem bank_inl (s : Stacks K) (t : ℕ) (k : K) : bank s t (.inl k) = s k := rfl

end TeamGuard

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamGuessWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamStack

/-- The word-width template, its temporary copy, and the guessed old word. -/
inductive Port | width | saved | out
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- States for guessing each bit and restoring the width template. -/
inductive State | scan | save (b : Bool) | choose | write (b : Bool) | restore | put (b : Bool) | done
  deriving DecidableEq, Fintype

/-- The guessed bits are emitted in reverse temporal order. No guess is made for padding. -/
def code : StackCode Port State
  | .scan => .pop .width fun b => b.elim .restore .save
  | .save b => .push .saved b .choose
  | .choose => .choose (.write false) (.write true)
  | .write b => .push .out b .scan
  | .restore => .pop .saved fun b => b.elim .done .put
  | .put b => .push .width b .restore
  | .done => .halt true

/-- Stack contents during a word guess. -/
def bank (width saved out : List Bool) : Stacks Port
  | .width => width
  | .saved => saved
  | .out => out

variable {K Q : Type*} [DecidableEq K]

end TeamGuessWord

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBytecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

open VPVNP.RAMTape

/-- Instructions for Boolean tests and signed weights inside one cell. -/
inductive Op where
  | literal (bit : Bool)
  | guess
  | read (offset : ℕ)
  | nand
  | guard
  | sign
  deriving DecidableEq

/-- Prefix code for a single instruction. A read offset is unary in the private working copy. -/
def Op.bits : Op → List Bool
  | .literal b => [false, b]
  | .guess => [true, false]
  | .read k => [true, true, false] ++ List.replicate k true ++ [false]
  | .nand => [true, true, true, false]
  | .guard => [true, true, true, true, false]
  | .sign => [true, true, true, true, true]

/-- Three independent bit stacks used by the finite instruction interpreter. -/
inductive Port where
  | stream | values | scratch
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Accumulated guard and sign, retained across all instructions. -/
structure Flags where
  /-- All checks up to this point passed. -/
  ok : Bool
  /-- Parity of the selected negative factors. -/
  minus : Bool
  deriving DecidableEq, Fintype

/-- Finite control for prefix decoding, a temporary Boolean, and the two sweeps of a read. -/
inductive Phase where
  | fetch | literal | second | third | fourth | fifth
  | choose | emit (b : Bool) | seek | advance | save (b : Bool)
  | restore (b : Bool) | putBack (value bit : Bool) | pick | replace (b : Bool)
  | nandFirst | nandSecond (b : Bool) | guard | sign | stop | bad
  deriving DecidableEq, Fintype

/-- A complete instruction-boundary control label. -/
abbrev State := Flags × Phase

def decode (f : Flags) (lo hi : Phase) : Option Bool → State
  | none => (f, .bad)
  | some false => (f, lo)
  | some true => (f, hi)

/-- Fixed signed stack machine. Unused suffixes of a truncated instruction reject. -/
def code : StackCode Port State
  | (f, .fetch) => .pop .stream fun v => v.elim (f,.stop) (fun b => (f, if b then .second else .literal))
  | (f, .literal) => .pop .stream fun v => v.elim (f,.bad) (fun b => (f,.emit b))
  | (f, .second) => .pop .stream (decode f .choose .third)
  | (f, .third) => .pop .stream (decode f .seek .fourth)
  | (f, .fourth) => .pop .stream (decode f .nandFirst .fifth)
  | (f, .fifth) => .pop .stream (decode f .guard .sign)
  | (f, .choose) => .choose (f,.emit false) (f,.emit true)
  | (f, .emit b) => .push .values b (f,.fetch)
  | (f, .seek) => .pop .stream (decode f .pick .advance)
  | (f, .advance) => .pop .values fun v => v.elim (f,.seek) (fun b => (f,.save b))
  | (f, .save b) => .push .scratch b (f,.seek)
  | (f, .pick) => .pop .values fun v => v.elim (f,.restore false) (fun b => (f,.replace b))
  | (f, .replace b) => .push .values b (f,.restore b)
  | (f, .restore b) => .pop .scratch fun v => v.elim (f,.emit b) (fun x => (f,.putBack b x))
  | (f, .putBack b x) => .push .values x (f,.restore b)
  | (f, .nandFirst) => .pop .values fun v => (f, .nandSecond (v.getD false))
  | (f, .nandSecond b) => .pop .values fun v => (f, .emit (!(b && v.getD false)))
  | (f, .guard) => .pop .values fun v => (⟨f.ok && v.getD false, f.minus⟩,.fetch)
  | (f, .sign) => .pop .values fun v => (⟨f.ok, f.minus ^^ v.getD false⟩,.fetch)
  | (f, .stop) => .halt f.ok
  | (_, .bad) => .halt false

/-- Only a successful terminal contributes its accumulated sign. -/
def negative : State → Bool := fun q => q.1.minus

/-- Input stream, persistent Boolean values and scan scratch. -/
def bank (stream values scratch : List Bool) : Stacks Port
  | .stream => stream
  | .values => values
  | .scratch => scratch

@[simp] theorem setStream (s v a s' : List Bool) :
    Function.update (bank s v a) .stream s' = bank s' v a := by funext i; cases i <;> simp [bank]

@[simp] theorem setValues (s v a v' : List Bool) :
    Function.update (bank s v a) .values v' = bank s v' a := by funext i; cases i <;> simp [bank]

@[simp] theorem setScratch (s v a a' : List Bool) :
    Function.update (bank s v a) .scratch a' = bank s v a' := by funext i; cases i <;> simp [bank]

/-- Stack and flag effect of one private instruction with its choice bit supplied. -/
def Op.effect (f : Flags) (v : List Bool) (choice : Bool) : Op → Flags × List Bool
  | .literal b => (f, b :: v)
  | .guess => (f, choice :: v)
  | .read k => (f, (v.drop k).head?.getD false :: v)
  | .nand => (f, (!(v.head?.getD false && v.tail.head?.getD false)) :: v.tail.tail)
  | .guard => (⟨f.ok && v.head?.getD false, f.minus⟩, v.tail)
  | .sign => (⟨f.ok, f.minus ^^ v.head?.getD false⟩, v.tail)

/-- A uniform branch clock for one instruction at any initial stack contents. -/
def Op.ticks : Op → ℕ
  | .literal _ => 3
  | .guess => 4
  | .read k => 5*k+8
  | .nand => 7
  | .guard | .sign => 6

/-- Contiguous binary encoding of the whole working instruction stream. -/
def stream (program : List Op) : List Bool := program.flatMap Op.bits

/-- Worst-case branch clock, including the end-of-stream test and terminal instruction. -/
def budget (program : List Op) : ℕ := (program.map Op.ticks).sum + 2

/-- Signed private multiplicity, summing both children only at genuine fresh guesses. -/
def value : List Op → Flags → List Bool → ℤ
  | [], f, _ => TeamTape.haltWeight f.ok f.minus
  | .guess :: ops, f, v => value ops f (false :: v) + value ops f (true :: v)
  | o :: ops, f, v => let (f', v') := o.effect f v false; value ops f' v'

end CellMacro

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)

/-- An integer expression over constants and enclosing loop counters. -/
inductive NatExpr where
  | lit (n : ℕ)
  | index (depth : ℕ)
  | add (a b : NatExpr)
  | mul (a b : NatExpr)
  | sub (a b : NatExpr)
  deriving DecidableEq

/-- Evaluate a generator address without reading any nondeterministic wire bits. -/
def NatExpr.eval (env : List ℕ) : NatExpr → ℕ
  | .lit n => n
  | .index i => env.getD i 0
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .sub a b => a.eval env - b.eval env

/-- Instructions in the private generator, with lexical bounds and addresses.
`bit` extracts a bit of an index or a parameter at expansion time. `fixed` emits
one instruction without inspecting the value bank. -/
inductive Stmt where
  | nil
  | fixed (op : Op)
  | read (address : NatExpr)
  | bit (value index : NatExpr)
  | seq (left right : Stmt)
  | loop (bound : NatExpr) (body : Stmt)
  | ifEq (a b : NatExpr) (yes no : Stmt)
  deriving DecidableEq

/-- Privately unfold the loops, emitting the elementary stack instructions in order. -/
def Stmt.expand (s : Stmt) (env : List ℕ) : List Op :=
  match s with
  | .nil => []
  | .fixed op => [op]
  | .read a => [.read (a.eval env)]
  | .bit v i => [.literal ((v.eval env).testBit (i.eval env))]
  | .seq a b => a.expand env ++ b.expand env
  | .loop bound body => (List.range (bound.eval env)).flatMap fun i => body.expand (i :: env)
  | .ifEq a b yes no => if a.eval env = b.eval env then yes.expand env else no.expand env

/-- Concatenate generator fragments without duplicating either branch of an iteration. -/
def sequence (fs : List Stmt) : Stmt := fs.foldr Stmt.seq .nil

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PrimedInputRAMHeaders
section

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {w : ℕ}

/-- Represent a Boolean header or shared bit by a zero or one RAM word. -/
def encodeBit (w : ℕ) (b : Bool) : Word w := if b then 1 else 0

@[simp] theorem encodeBit_eq_one (hw : 0 < w) (b : Bool) :
    encodeBit w b = 1 ↔ b = true := by
  cases b
  · have h : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
    simp [encodeBit, Fin.ext_iff, Nat.mod_eq_of_lt h]
  · simp [encodeBit]

/-- The left, middle or right cut length stored in the corresponding one of the first three
header words. -/
def cutLength (L : Lengths) (i : Fin 3) : ℕ :=
  if i = 0 then L.leftCut else if i = 1 then L.middleCut else L.rightCut

/-- Lay out the three cut lengths, group indices, advice, exterior bits and nominated histogram
in external memory, padding the unused cells with zero. -/
def headerMemory (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w)) (a : ℕ) : Word w :=
  if h : a < 3 then Fin.ofNat _ (cutLength L ⟨a,h⟩) else
  if h : a < 3 + L.index then encodeBit w (hdr (.group 0 ⟨a-3, by omega⟩)) else
  if h : a < 3 + 2*L.index then encodeBit w (hdr (.group 1 ⟨a-3-L.index, by omega⟩)) else
  if h : a < 3 + 2*L.index + L.advice then
    encodeBit w (hdr (.advice ⟨a-(3+2*L.index), by omega⟩)) else
  let base := 3 + 2*L.index + L.advice
  if h : a < base + L.leftCut then encodeBit w (hdr (.leftCut ⟨a-base, by omega⟩)) else
  if hcut : a < base + L.cutCapacity then 0 else
  if h : a < base + L.cutCapacity + L.rightCut then
    encodeBit w (hdr (.rightCut ⟨a-(base+L.cutCapacity), by omega⟩)) else
  if a < Header.count L then 0 else hist[a-Header.count L]?.getD 0

@[simp] theorem headerMemory_length (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w))
    (j : Fin 3) :
    headerMemory L hdr hist j.val = Fin.ofNat _ (cutLength L j) := by
  simp [headerMemory, j.isLt]

variable {L : Lengths} {n r H : ℕ}

namespace Layout

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplaySlot
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary

variable {h d w : ℕ}

/-- Parsing a raw five-word slot and re-encoding it reproduces every word, including the
all-zero encoding of an empty slot. -/
abbrev Canonical (hw : 2 ≤ w) (a : RawSlot w) := (recordFormat hw).words ((recordFormat hw).parse a) = a

/-- The raw five words at the exact bit address used by the checked RAM scan. -/
def fieldWords (w : ℕ) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2) (i : Fin (2^h)) :
    RawSlot w :=
  (arrayBits 5 w).symm (fun bit => incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val))

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortStream
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStream

open RAMSort RAMLayout Boundary SortReplay

variable {h d H w : ℕ}

/-- Every nonlocal layer consumes its two blocks, in send/receive order.
The addressed words are reconstructed directly from arbitrary incident bits. -/
def bytes (w : ℕ) (raw : ℕ → Bool) (s : Stage (h+d)) : List Bool :=
  if s.stride < h then [] else
    blockBytes (List.ofFn (fieldWords w raw s 0)) ++ blockBytes (List.ofFn (fieldWords w raw s 1))

end RAMTape.SortStream

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

open VPVNP.RAMTape

/-- A binary track of a two-sided tape. The nearest neighbor is first in each list.
Unoccupied cells beyond either end are blank (zero). -/
structure Track where
  /-- Cells to the left in nearest-first order. -/
  left : List Bool
  /-- The scanned bit. -/
  head : Bool
  /-- Cells to the right in nearest-first order. -/
  right : List Bool

/-- Write the scanned cell and either stay, move left (`some false`) or move right
(`some true`). -/
def Track.move (t : Track) (write : Bool) : Option Bool → Track
  | none => { t with head := write }
  | some false => ⟨t.left.tail, t.left.head?.getD false, write :: t.right⟩
  | some true => ⟨write :: t.left, t.right.head?.getD false, t.right.tail⟩

/-- Finite table entry, with the head symbols already decoded by the current control. -/
structure Command (Q : Type*) (d : ℕ) where
  /-- Continuing native control state. -/
  next : Q
  /-- Bit written at each scanned position. -/
  write : Fin d → Bool
  /-- Direction of each track, shared by all tracks of a single tape. -/
  direction : Fin d → Option Bool
  deriving Fintype

/-- Signed accepting/rejecting halts, deterministic transitions and binary choices. -/
inductive Choice (Q : Type*) (d : ℕ)
  | halt (accept negative : Bool)
  | one (cmd : Command Q d)
  | two (low high : Command Q d)

/-- A fixed private machine with `d` binary tracks. -/
abbrev Table (Q : Type*) (d : ℕ) := Q → (Fin d → Bool) → Choice Q d

variable {Q : Type*} {d : ℕ}

/-- The complete simultaneous write and motion of one native transition. -/
def Command.apply (cmd : Command Q d) (t : Fin d → Track) : Fin d → Track :=
  fun j => (t j).move (cmd.write j) (cmd.direction j)

/-- Left and right bit-stack indices. -/
abbrev Port (d : ℕ) := Fin d × Bool

/-- The unbounded private tape memory represented by bit stacks. -/
def bank (t : Fin d → Track) : Stacks (Port d)
  | (i, false) => (t i).left
  | (i, true) => (t i).right

/-- The finitely many scanned bits kept in the simulation's control. -/
def heads (t : Fin d → Track) : Fin d → Bool := fun i => (t i).head

/-- Finite simulation phases. A sweep cursor equal to `d` finishes the transition. -/
inductive State (Q : Type*) (d : ℕ) where
  | ready (q : Q) (bits : Fin d → Bool)
  | sweep (cmd : Command Q d) (cursor : Fin (d + 1)) (bits : Fin d → Bool)
  | popSide (cmd : Command Q d) (cursor : Fin d) (side : Bool) (bits : Fin d → Bool)
  | stay (cmd : Command Q d) (cursor : Fin d) (bits : Fin d → Bool)
  deriving Fintype

/-- Elementary bit-stack instructions for one fixed private routine. The state table
and named stacks depend on the machine and alphabet, independently of the time bound. -/
def code (P : Table Q d) : StackCode (Port d) (State Q d)
  | .ready q bs =>
    match P q bs with
    | .halt accept _ => .halt accept
    | .one cmd => .goto (.sweep cmd 0 bs)
    | .two low high => .choose (.sweep low 0 bs) (.sweep high 0 bs)
  | .sweep cmd i bs =>
    if hi : i.val < d then
      let j : Fin d := ⟨i, hi⟩
      match cmd.direction j with
      | none => .goto (.stay cmd j bs)
      | some side => .push (j, !side) (cmd.write j) (.popSide cmd j side bs)
    else .goto (.ready cmd.next bs)
  | .stay cmd j bs => .goto (.sweep cmd j.succ (Function.update bs j (cmd.write j)))
  | .popSide cmd j side bs => .pop (j, side) fun b =>
    .sweep cmd j.succ (Function.update bs j (b.getD false))

/-- The sign of a compiled terminal state. -/
def negative (P : Table Q d) : State Q d → Bool
  | .ready q bs => match P q bs with | .halt _ sign => sign | _ => false
  | _ => false

def updateLane (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) : Fin d → Track :=
  Function.update t i ((cmd.apply t) i)

def partialTape (cmd : Command Q d) (t : Fin d → Track) (p : ℕ) : Fin d → Track :=
  fun j => if j.val < p then cmd.apply t j else t j

/-- The signed path sum of the native multitape table at a given transition bound. -/
def paths (P : Table Q d) : ℕ → Q → (Fin d → Track) → ℤ
  | 0, _, _ => 0
  | fuel + 1, q, t => match P q (heads t) with
    | .halt accept sign => TeamTape.haltWeight accept sign
    | .one c => paths P fuel c.next (c.apply t)
    | .two low high => paths P fuel low.next (low.apply t) + paths P fuel high.next (high.apply t)

end TeamPrivateTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateRepresentation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTape

variable {Q Γ : Type*} {m g d : ℕ}

/-- Finite-width symbol encoding with the correct implicit symbol past either end. -/
structure Alphabet (Γ : Type*) (g : ℕ) where
  /-- Blank symbol beyond the visited cells. -/
  blank : Γ
  /-- Injective fixed-width representation. -/
  bits : Γ ↪ (Fin g → Bool)
  /-- Empty bit stacks give the native blank symbol. -/
  blank_bits : bits blank = fun _ => false

/-- A one-hot track encoding with the blank assigned the all-zero word. -/
noncomputable def Alphabet.ofFintype [Fintype Γ] (blank : Γ) : Alphabet Γ (Fintype.card Γ) := by
  classical
  let e := Fintype.equivFin Γ
  let f (x : Γ) (i : Fin (Fintype.card Γ)) := decide (x ≠ blank ∧ e x = i)
  refine ⟨blank, ⟨f, ?_⟩, ?_⟩
  · intro x y h
    by_contra hxy
    by_cases hx : x = blank
    · have hy : y ≠ blank := by rintro rfl; exact hxy hx
      have h' := congrFun h (e y)
      simp [f, hx, hy] at h'
    · have h' := congrFun h (e x)
      have hyx : e y ≠ e x := fun he => hxy (e.injective he).symm
      simp [f, hx, hyx] at h'
  · funext i; simp [f]

/-- Decode a symbol in the fixed control, treating an unused bit pattern as blank. -/
noncomputable def Alphabet.read (a : Alphabet Γ g) (b : Fin g → Bool) : Γ :=
  open Classical in if h : ∃ x, a.bits x = b then h.choose else a.blank

/-- Ordinary two-sided tape with an arbitrary symbol type. -/
structure SymbolTape (Γ : Type*) where
  /-- Nearest left neighbor first. -/
  left : List Γ
  /-- The scanned symbol. -/
  head : Γ
  /-- Nearest right neighbor first. -/
  right : List Γ

/-- Simultaneous write and stay/left/right transition at a native tape. -/
def SymbolTape.move (t : SymbolTape Γ) (blank write : Γ) : Option Bool → SymbolTape Γ
  | none => { t with head := write }
  | some false => ⟨t.left.tail, t.left.head?.getD blank, write :: t.right⟩
  | some true => ⟨write :: t.left, t.right.head?.getD blank, t.right.tail⟩

/-- One bit plane of a symbol tape. -/
def SymbolTape.track (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g) : Track :=
  ⟨t.left.map (fun x => a.bits x j), a.bits t.head j, t.right.map (fun x => a.bits x j)⟩

/-- A finite native transition on `m` symbol tapes. -/
structure TapeCommand (Q Γ : Type*) (m : ℕ) where
  /-- Next machine state. -/
  next : Q
  /-- Symbols written in parallel. -/
  write : Fin m → Γ
  /-- Directions assigned to the tapes. -/
  direction : Fin m → Option Bool

/-- One native simultaneous multitape step. -/
def TapeCommand.apply (cmd : TapeCommand Q Γ m) (blank : Γ) (ts : Fin m → SymbolTape Γ) :
    Fin m → SymbolTape Γ := fun i => (ts i).move blank (cmd.write i) (cmd.direction i)

/-- Synchronize all bit tracks of each tape while writing its new symbol. -/
def TapeCommand.tracks (c : TapeCommand Q Γ m) (a : Alphabet Γ g) : Command Q (m*g) :=
  ⟨c.next, fun j => a.bits (c.write (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2,
    fun j => c.direction (finProdFinEquiv.symm j).1⟩

/-- Flatten tape and bit coordinates into the interpreter's fixed finite track set. -/
def tracks (a : Alphabet Γ g) (ts : Fin m → SymbolTape Γ) : Fin (m*g) → Track :=
  fun j => (ts (finProdFinEquiv.symm j).1).track a (finProdFinEquiv.symm j).2

/-- Native table choices on the entire tuple of scanned symbols. -/
inductive TapeChoice (Q Γ : Type*) (m : ℕ) where
  | halt (accept negative : Bool)
  | one (cmd : TapeCommand Q Γ m)
  | two (low high : TapeCommand Q Γ m)

/-- Fixed finite-state, finite-alphabet multitape transition table. -/
abbrev TapeTable (Q Γ : Type*) (m : ℕ) := Q → (Fin m → Γ) → TapeChoice Q Γ m

/-- The table after compiling symbols into fixed bit tracks. -/
noncomputable def trackTable (a : Alphabet Γ g) (P : TapeTable Q Γ m) : Table Q (m*g) := fun q h =>
  match P q (fun i => a.read (fun j => h (finProdFinEquiv (i,j)))) with
  | .halt accept sign => .halt accept sign
  | .one c => .one (c.tracks a)
  | .two l r => .two (l.tracks a) (r.tracks a)

/-- Signed multiplicity of the finite-alphabet native paths. -/
def tapePaths (P : TapeTable Q Γ m) (blank : Γ) : ℕ → Q → (Fin m → SymbolTape Γ) → ℤ
  | 0, _, _ => 0
  | t+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt accept sign => TeamTape.haltWeight accept sign
    | .one c => tapePaths P blank t c.next (c.apply blank ts)
    | .two l r => tapePaths P blank t l.next (l.apply blank ts) +
        tapePaths P blank t r.next (r.apply blank ts)

/-- Arbitrary binary input is placed on the selected tape, with its first cell scanned.
All other tapes start blank. -/
def input (blank : Γ) (digit : Bool → Γ) (inputTape : Fin m) (bs : List Bool) : Fin m → SymbolTape Γ :=
  fun i => if i = inputTape then ⟨[], (bs.map digit).head?.getD blank, (bs.map digit).tail⟩
    else ⟨[], blank, []⟩

/-- Total number of occupied unbounded bit-stack cells. -/
def cells (t : Fin d → Track) : ℕ := ∑ j, ((t j).left.length + (t j).right.length)

end TeamPrivateTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateInput

open VPVNP.RAMTape TeamPrivateTape

variable {g m : ℕ} {Γ R : Type*}

/-- Ports touched by the input loader. Each lane is one right-neighbor stack. -/
inductive Port (g : ℕ)
  /-- Unconsumed binary input, first bit at the top. -/
  | raw
  /-- Holds the reversed tail while the loader fills the output lanes. -/
  | scratch
  /-- Right-neighbor bits of one symbol track of the selected input tape. -/
  | lane (j : Fin g)
  deriving DecidableEq, Fintype

/-- The first digit, the digit being distributed, and the bounded lane cursor are finite. -/
inductive State (g : ℕ)
  /-- Pop the initial scanned digit, including the empty-input case. -/
  | start
  /-- Read the next bit of the tail. -/
  | reverse (head : Option Bool)
  /-- Save one tail bit on the reversal stack. -/
  | stash (head : Option Bool) (b : Bool)
  /-- Read the next bit from the reversed tail. -/
  | take (head : Option Bool)
  /-- Push the encoded digit onto the remaining symbol tracks. -/
  | spread (head : Option Bool) (b : Bool) (j : Fin (g+1))
  /-- Return the original first digit to the simulator. -/
  | done (head : Option Bool)
  deriving Fintype

/-- Fixed elementary instructions for any binary-to-symbol encoding. -/
def code (enc : Bool → Fin g → Bool) : StackCode (Port g) (State g)
  | .start => .pop .raw .reverse
  | .reverse h => .pop .raw fun b => b.elim (.take h) (.stash h)
  | .stash h b => .push .scratch b (.reverse h)
  | .take h => .pop .scratch fun b => b.elim (.done h) (fun x => .spread h x 0)
  | .spread h b j => if hj : j.val < g then
      .push (.lane ⟨j.val, hj⟩) (enc b ⟨j.val, hj⟩) (.spread h b (⟨j.val, hj⟩ : Fin g).succ)
    else .goto (.take h)
  | .done _ => .halt false

/-- Raw stack, reversal scratch, and the right neighbors in each bit plane. -/
def store (raw scratch : List Bool) (lanes : Fin g → List Bool) : Stacks (Port g)
  | .raw => raw
  | .scratch => scratch
  | .lane j => lanes j

variable (enc : Bool → Fin g → Bool) (h : Option Bool)

def filledLanes (b : Bool) (z : Fin g → List Bool) (n : ℕ) (j : Fin g) : List Bool :=
  if j.val < n then enc b j :: z j else z j

/-- Exact loading time, valid also for an empty input or zero symbol tracks. -/
def steps (g : ℕ) (bs : List Bool) : ℕ := (g+4)*bs.tail.length+3

/-- Raw and scratch stacks alongside the full bank of native tape bit tracks. -/
abbrev NativePort (m g : ℕ) := Bool ⊕ TeamPrivateTape.Port (m*g)

/-- Install the loader's output lanes as the selected tape's right-neighbor stacks. -/
def ports (i : Fin m) : Port g → NativePort m g
  | .raw => .inl false
  | .scratch => .inl true
  | .lane j => .inr (finProdFinEquiv (i,j), true)

/-- Before loading, only the raw binary input port is occupied. -/
def initial (bs : List Bool) : Stacks (NativePort m g) :=
  Sum.elim (fun b => if b then [] else bs) (fun _ => [])

/-- The native simulator sees its prescribed tape bank, with both loader auxiliaries empty. -/
def loaded (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    Stacks (NativePort m g) := Sum.elim (fun _ => []) (bank (tracks a (input a.blank digit i bs)))

/-- Fixed lookup of the initial scanned bits from the first pop of the input stack. -/
def headBits (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (b : Option Bool) :
    Fin (m*g) → Bool := fun j =>
  let p := finProdFinEquiv.symm j
  if p.1 = i then a.bits ((b.map digit).getD a.blank) p.2 else false

/-- Replace the return for each possible first pop by the caller's simulator entry for
the corresponding native tuple of scanned bits. -/
def withHead (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R) : State g → R
  | .done h => entry (headBits a digit i h)
  | q => label q

end TeamPrivateInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamGuessReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamPrivateFragment

variable {K Q : Type} [DecidableEq K]

theorem set_bank (w s out bits : List Bool) (p : Port) :
    Function.update (bank w s out) p bits = match p with
      | .width => bank bits s out | .saved => bank w bits out | .out => bank w s bits := by
  funext j; cases p <;> cases j <;> rfl

end TeamGuessWord

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateCall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape TeamPrivateFragment VPVNP.RAMTape
open VPVNP.BurstRAM (Word)

variable {Q Γ S : Type*} {w m g d : ℕ}

/-- Replay an exact private choice tape for at most `fuel` native steps, counting
the final halt check. Running out of fuel or bits, or leaving surplus bits, rejects. -/
def evaluate (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option (Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | f+1, q, t, bits => match P q (heads t) with
    | .halt accept neg => if bits = [] then some (if accept then some neg else none, t) else none
    | .one c => evaluate P f c.next (c.apply t) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l; evaluate P f c.next (c.apply t) tail

/-- Little-endian fixed-width encoding of the words supplied to one private call. -/
def inputBits (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun x => List.ofFn (fun i : Fin w => x.val.testBit i.val))

/-- Decode the three possible terminal weights. -/
def sign : Option Bool → TeamRAM.Sign
  | none => .zero
  | some false => .plus
  | some true => .minus

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateValue

open TeamPrivateTape VPVNP.RAMTape

variable {Q Γ : Type} {m g d : ℕ}

/-- All branches, including rejecting ones, reach a native terminal by the given clock. -/
def Stops (P : Table Q d) : ℕ → Q → (Fin d → Track) → Prop
  | 0, _, _ => False
  | f+1, q, t => match P q (heads t) with
    | .halt .. => True
    | .one c => Stops P f c.next (c.apply t)
    | .two l r => Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t)

/-- The ordinary multitape stopping bound for all branches at the native symbol level. -/
def TapeStops (P : TapeTable Q Γ m) (blank : Γ) : ℕ → Q → (Fin m → SymbolTape Γ) → Prop
  | 0, _, _ => False
  | f+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt .. => True
    | .one c => TapeStops P blank f c.next (c.apply blank ts)
    | .two l r => TapeStops P blank f l.next (l.apply blank ts) ∧ TapeStops P blank f r.next (r.apply blank ts)

def ambient (t : Fin d → Track) : Stacks (Bool ⊕ Port d) :=
  Sum.elim (fun _ => []) (bank t)

variable (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m) (start : Q)

theorem install_eq (t u : Fin (m*g) → Track) :
    installStacks Sum.inr (ambient t) (bank u) = ambient u := by
  funext k
  cases k with
  | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
  | inr p => exact installStacks_at Sum.inr_injective _ _ _

end TeamPrivateValue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactOutcomes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape
open scoped BigOperators

variable {Q : Type*} {d : ℕ}

def prepend (b : Bool) :
    (List Bool × TeamRAM.Sign) ↪ List Bool × TeamRAM.Sign where
  toFun x := (b :: x.1, x.2)
  inj' := by rintro ⟨xs, s⟩ ⟨ys, t⟩ h; simpa using h

/-- The consumed choice strings and their terminal signs within the native clock. -/
def outcomes (P : Table Q d) : ℕ → Q → (Fin d → Track) → Finset (List Bool × TeamRAM.Sign)
  | 0, _, _ => ∅
  | f + 1, q, t => match P q (heads t) with
    | .halt accept neg => {([], sign (if accept then some neg else none))}
    | .one c => outcomes P f c.next (c.apply t)
    | .two l r => (outcomes P f l.next (l.apply t)).map (prepend false) ∪
        (outcomes P f r.next (r.apply t)).map (prepend true)

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplayRow
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMSort RAMMemory RAMBoundary

variable {h d w : ℕ}

/-- Return the operand chosen by a minimum or maximum comparison, with the
same equality convention as the finite comparator. -/
def pick (keepMin : Bool) (a b : OrderedSlot (Word w)) : OrderedSlot (Word w) :=
  if decide (a ≤ b) == keepMin then a else b

def rowBit (s : Stage (h+d)) (v : Fin (2^d)) (i : Fin (2^h)) : Bool :=
  let g := v.val*2^h+i.val
  g.testBit s.stride == g.testBit s.phase

variable (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
  (cur : Wires h (OrderedSlot (Word w))) (i : Fin (2^h))

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBooleanBytecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Boolean expressions used in a sparse guard, with parameter-dependent static addresses. -/
inductive Term where
  | lit (b : Bool)
  | wire (a : NatExpr)
  | paramBit (a i : NatExpr)
  | not (a : Term)
  | and (a b : Term)
  | or (a b : Term)
  deriving DecidableEq

/-- Value of a guard at its lexical counters and immutable wire bank. -/
def Term.eval (env : List ℕ) (bank : ℕ → Bool) : Term → Bool
  | .lit b => b
  | .wire a => bank (a.eval env)
  | .paramBit a i => (a.eval env).testBit (i.eval env)
  | .not a => !(a.eval env bank)
  | .and a b => a.eval env bank && b.eval env bank
  | .or a b => a.eval env bank || b.eval env bank

/-- Value of the named wire, with the zero extension used by the private machine. -/
def lookup (v : List Bool) (i : ℕ) : Bool := (v.drop i).head?.getD false

/-- Negate the top of the value stack. -/
def flip : Stmt := .seq (.fixed (.read 0)) (.fixed .nand)

/-- Emit an arithmetic-indexed Boolean expression above `d` scratch values. -/
def Term.emit : Term → ℕ → Stmt
  | .lit b, _ => .fixed (.literal b)
  | .wire a, d => .read (.add (.lit d) a)
  | .paramBit a i, _ => .bit a i
  | .not a, d => .seq (a.emit d) flip
  | .and a b, d => sequence [a.emit d, b.emit (d + 1), .fixed .nand, flip]
  | .or a b, d => sequence [a.emit d, flip, b.emit (d + 1), flip, .fixed .nand]

/-- Boolean equality, used for cable and transcript checks. -/
def Term.equal (a b : Term) : Term := .or (.and a b) (.and (.not a) (.not b))

/-- Boolean implication, used to guard a routing equality by a selector code. -/
def Term.implies (a b : Term) : Term := .or (.not a) b

/-- Conjunction of a list of local tests. -/
def Term.all (xs : List Term) : Term := xs.foldr Term.and (.lit true)

/-- Disjunction of a list of local tests. -/
def Term.any (xs : List Term) : Term := xs.foldr Term.or (.lit false)

@[simp] theorem Term.eval_equal (a b : Term) (env : List ℕ) (bank : ℕ → Bool) :
    (a.equal b).eval env bank = decide (a.eval env bank = b.eval env bank) := by
  simp only [equal, eval]
  cases a.eval env bank <;> cases b.eval env bank <;> rfl

@[simp] theorem Term.eval_all (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.all xs).eval env bank = xs.all (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.all, eval] at ih ⊢; rw [ih]

@[simp] theorem Term.eval_any (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.any xs).eval env bank = xs.any (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.any, eval] at ih ⊢; rw [ih]

/-- Compile a guard while preserving the immutable bank. -/
def Term.guard (a : Term) : Stmt := .seq (a.emit 0) (.fixed .guard)

/-- Multiply the private sign by minus one exactly when the expression holds. -/
def Term.sign (a : Term) : Stmt := .seq (a.emit 0) (.fixed .sign)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTermCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in a local Boolean expression. -/
def Term.nodes : Term → ℕ
  | .lit _ | .wire _ | .paramBit .. => 1
  | .not a => a.nodes+1
  | .and a b | .or a b => a.nodes+b.nodes+1

/-- Every named wire read by the expression lies at most at address `A`. -/
def Term.Bounded (e : List ℕ) (A : ℕ) : Term → Prop
  | .lit _ | .paramBit .. => True
  | .wire x => x.eval e ≤ A
  | .not a => a.Bounded e A
  | .and a b | .or a b => a.Bounded e A ∧ b.Bounded e A

/-- Length of the fully expanded private instruction stream in binary symbols. -/
def work (s : Stmt) (e : List ℕ) := (stream (s.expand e)).length

@[simp] theorem work_seq (a b : Stmt) (e : List ℕ) : work (.seq a b) e = work a e + work b e := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_fixed (o : Op) (e : List ℕ) : work (.fixed o) e = o.bits.length := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_flip (e : List ℕ) : work flip e = 8 := rfl

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCompactSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in an address expression, with binary fields counted as leaves. -/
def NatExpr.mass : NatExpr → ℕ
  | .lit _ | .index _ => 1
  | .add a b | .mul a b | .sub a b => 1+a.mass+b.mass

/-- Largest numeral or lexical depth in an address expression. -/
def NatExpr.field : NatExpr → ℕ
  | .lit n | .index n => n
  | .add a b | .mul a b | .sub a b => max a.field b.field

/-- Node count in the serialized command tree; address subtrees are included. -/
def Stmt.mass : Stmt → ℕ
  | .nil | .fixed _ => 1
  | .read a => 1+a.mass
  | .bit a i => 1+a.mass+i.mass
  | .seq a b => 1+a.mass+b.mass
  | .loop a s => 1+a.mass+s.mass
  | .ifEq a b s t => 1+a.mass+b.mass+s.mass+t.mass

/-- Largest binary literal in the finite descriptor. -/
def Stmt.field : Stmt → ℕ
  | .nil => 0
  | .fixed (.read j) => j
  | .fixed _ => 0
  | .read a => a.field
  | .bit a b => max a.field b.field
  | .seq a b => max a.field b.field
  | .loop a b => max a.field b.field
  | .ifEq a b s t => max (max a.field b.field) (max s.field t.field)

/-- Boolean syntax including all named arithmetic address expressions. -/
def Term.mass : Term → ℕ
  | .lit _ => 1
  | .wire a => 1+a.mass
  | .paramBit a b => 1+a.mass+b.mass
  | .not a => 1+a.mass
  | .and a b | .or a b => 1+a.mass+b.mass

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseChecks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Symbolic bit address of a copy and lane inside a bounded generator loop. -/
def Port.expr (p : Port) (i k : NatExpr) : NatExpr :=
  .add (.add (.lit p.base) (.mul i (.lit p.copyStride))) (.mul k (.lit p.laneStride))

@[simp] theorem Port.eval_expr (p : Port) (i k : NatExpr) (e : List ℕ) :
    (p.expr i k).eval e = p.atBit (i.eval e) (k.eval e) := rfl

/-- A deterministic compiler fragment checks a Boolean property and preserves the
value bank and accumulated sign for every following instruction stream. -/
def Checks (s : Stmt) (e : List ℕ) (test : (ℕ → Bool) → Bool) : Prop :=
  ∀ (ops : List Op) (f : Flags) (v : List Bool),
    value (s.expand e ++ ops) f v = value ops ⟨f.ok && test (lookup v), f.minus⟩ v

/-- One generator row handles every copy and lane of a zero-pinned range. -/
def zeroRow (copies lanes : ℕ) (p : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes) ((Term.wire (p.expr (.index 1) (.index 0))).not.guard))

/-- One generator row joins two repeated ranges lane for lane. -/
def equalRow (copies lanes : ℕ) (p q : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes)
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))).guard)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Prefix

/-- Number of matches among the first `i` entries of a fixed assignment. -/
def count (m : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => count m i + (m i).toNat

/-- Row-major address of a prefix flag. -/
def address (base cap i k : ℕ) : ℕ := base + i*(cap+1) + k

/-- The Boolean transition at count `k`; count zero has no predecessor on a match. -/
def next (m : Bool) (f : ℕ → Bool) (k : ℕ) : Bool :=
  ((!m) && f k) || (m && (if k = 0 then false else f (k-1)))

/-- Initial row: only zero matches occur in the empty prefix. -/
def Initial (cap : ℕ) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags 0 k = decide (k=0)

/-- A single row is obtained from its predecessor by a conditional unit shift. -/
def Step (cap i : ℕ) (m : Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  ∀ k ≤ cap, flags (i+1) k = next m (flags i) k

/-- The auxiliary flags pass their initialization and all prefix transitions. -/
def Valid (copies cap : ℕ) (m : ℕ → Bool) (flags : ℕ → ℕ → Bool) : Prop :=
  Initial cap flags ∧ ∀ i < copies, Step cap i (m i) flags

end CellSparse.Prefix

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLiteralLoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Each loop count occurs literally in the finite descriptor, including in unchosen branches. -/
def Stmt.LiteralLoops : Stmt → Prop
  | .seq a b => a.LiteralLoops ∧ b.LiteralLoops
  | .loop e b => (∃ k, e = .lit k) ∧ b.LiteralLoops
  | .ifEq _ _ y n => y.LiteralLoops ∧ n.LiteralLoops
  | _ => True

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Test a little-endian bit word against a fixed nonnegative integer. The
empty suffix also checks that no high bit of the integer remains. -/
def wordIs : List NatExpr → ℕ → Term
  | [], j => .lit (decide (j = 0))
  | a :: «as», j => .and ((Term.wire a).equal (.lit (decide (j % 2 = 1)))) (wordIs «as» (j / 2))

/-- Select the truth-table rows satisfying the requested test. Each row is emitted
once, with its actual integer row number. -/
def rowTest {α : Type} («as» : List NatExpr) (test : α → Bool) (rows : List α) : Term :=
  Term.any (rows.zipIdx.filterMap fun r => if test r.1 then some (wordIs «as» r.2) else none)

/-- Shift each local wire offset into its physical copy in the assignment bank. -/
def tableWires (offset : NatExpr) (wires : List ℕ) : List NatExpr :=
  wires.map fun i => .add offset (.lit i)

/-- First conjunct for a one-copy table: its Boolean read passes, or its signed
or gadget row exists. A unary weight checks exactly its announced use bit. -/
def factorPass (offset copy : NatExpr) : Factor → Term
  | .truth wires rows => rowTest (tableWires offset wires) id rows
  | .sign wires rows => rowTest (tableWires offset wires) (fun _ => true) rows
  | .gadget wires rows => rowTest (tableWires offset wires) (fun _ => true) rows
  | .unary i p => (Term.wire (.add offset (.lit i))).equal (.wire (p.expr copy (.lit 0)))

/-- Local negative weight for a passing entry. -/
def factorSign (offset : NatExpr) : Factor → Term
  | .sign wires rows => rowTest (tableWires offset wires) id rows
  | _ => .lit false

/-- Whether the observed table position names this gadget. The test reads the
ID, and never consults the corresponding field scalar. -/
def factorSelect (offset : NatExpr) (id : ℕ) : Factor → Term
  | .gadget wires rows => rowTest (tableWires offset wires) (fun r => decide (r = id)) rows
  | _ => .lit false

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGuessBlock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

/-- One three-instruction fragment discards a top slot by replacing it with
the constant truth value and consuming that truth value as a successful guard. -/
def discardBlock (n : ℕ) : List Op :=
  (List.replicate n [.literal false, .nand, .guard]).flatten

end CellMacro

namespace CellSparse

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal Diagonal.Layout
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- All exterior wire indices, one variable per physical direct-link bit. -/
abbrev Exterior (R r link : ℕ) := Routing.Block (R+1) × Fin r × Fin link

variable (G : Wiring R r t d link inner n Edge)

/-- Exterior and independently indexed team-local assignments combine to one assignment
on exactly the wires of the diagonal. -/
def assignments (ext : Exterior R r link → Bool) (int : Fin (R+1) → Edge → Bool) :
    Wire R r link Edge → Bool := Sum.elim (fun p => int p.1 p.2) ext

/-- Local input word, with the interior bits named solely in this team. -/
def Wiring.word (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (u : Fin (R+1)) (j : Fin r) : Fin n → Bool :=
  fun i => (G.slot (u,j) i).read pin (assignments ext (fun _ => int))

def exteriorBit (ext : Exterior R r link → Bool) (u : Fin (R+1)) (j : Fin r)
    (i : Fin (R*link)) : Bool :=
  let p := finProdFinEquiv.symm i
  ext (blockOf u (u.succAbove p.1) (u.ne_succAbove p.1),j,p.2)

def pinBit (pin : Fin d → Bool) (u : Fin (R+1)) (j : Fin r) {m : ℕ} (a : Fin m) : Bool :=
  if u = 0 then
    let p := finProdFinEquiv (j,a)
    if h : p.val < d then pin ⟨p.val,h⟩ else false
  else false

/-- Unmodified sequence of bits inspected by the finite processor table. -/
def Wiring.input (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (u : Fin (R+1)) (j : Fin r) : List Bool :=
  G.program ++ List.ofFn (G.literal u j) ++ List.ofFn (exteriorBit ext u j) ++
    List.ofFn (fun a : Fin (G.program.length+t) => pinBit pin u j a) ++
    List.ofFn (fun i => (G.interior j i).elim false int) ++
    List.replicate (n-(2*(G.program.length+t)+R*link+inner)) false

variable [Fintype Edge]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionReplayRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape

variable {K Q : Type*} [DecidableEq K]

theorem step_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂}
    (h₁ : StackStep C q s q₁ s₁) (h₂ : StackStep C q s q₂ s₂) : q₁ = q₂ ∧ s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- Two replay runs from the same tape contents to actual halting instructions have
identical elapsed time, terminal control (including the unread choice suffix), and stacks. -/
theorem terminal_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂ m n a b}
    (r₁ : StackRuns C m q s q₁ s₁) (r₂ : StackRuns C n q s q₂ s₂)
    (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) : m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  induction r₁ generalizing n with
  | nil =>
    cases r₂ with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons step _ => cases step <;> simp_all
  | cons step _ ih =>
    cases r₂ with
    | nil => cases step <;> simp_all
    | cons other tail =>
      obtain ⟨rfl,rfl⟩ := step_unique step other
      obtain ⟨he,hl,hs⟩ := ih tail h₁
      exact ⟨congrArg Nat.succ he,hl,hs⟩

/-- Read an accepting terminal label of a deterministic table within its physical clock.
An unresolved choice has no deterministic witness. -/
def observe (C : StackCode K Q) (label : Q → Option Bool) : ℕ → Q → Stacks K → Option Bool
  | 0, _, _ => none
  | n+1, q, s => match C q with
    | .push k b next => observe C label n next (Function.update s k (b :: s k))
    | .pop k f => observe C label n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto next => observe C label n next s
    | .choose .. => none
    | .halt a => if a then label q else none

theorem observe_runs {C : StackCode K Q} {m q s q' s'} (r : StackRuns C m q s q' s')
    (label : Q → Option Bool) (t : ℕ) : observe C label (t+m) q s = observe C label t q' s' := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simp_all [observe]

/-- A nonzero observation requires an actual deterministic run to an accepting halt.
The halt itself consumes one clock tick. -/
theorem observe_iff (C : StackCode K Q) (label : Q → Option Bool) (t : ℕ) (q : Q) (s : Stacks K) (z : Bool) :
    observe C label t q s = some z ↔
      ∃ k < t, ∃ u out, StackRuns C k q s u out ∧ C u = .halt true ∧ label u = some z := by
  constructor
  · induction t generalizing q s with
    | zero => simp [observe]
    | succ t ih =>
      intro h
      have extend {u next} (step : StackStep C q s u next) (val : observe C label t u next = some z) :
          ∃ k < t+1, ∃ v out, StackRuns C k q s v out ∧ C v = .halt true ∧ label v = some z := by
        obtain ⟨k,hk,v,out,run,halt,hlabel⟩ := ih u next val
        exact ⟨k+1,by omega,v,out,.cons step run,halt,hlabel⟩
      cases hc : C q with
      | push i b u => exact extend (.push hc) (by simpa [observe,hc] using h)
      | pop i f => exact extend (.pop hc) (by simpa [observe,hc] using h)
      | goto u => exact extend (.goto hc) (by simpa [observe,hc] using h)
      | choose low high => simp [observe,hc] at h
      | halt a =>
        cases a
        · simp [observe,hc] at h
        · exact ⟨0,Nat.zero_lt_succ _,q,s,.nil ..,hc,by simpa [observe,hc] using h⟩
  · rintro ⟨k,hk,u,out,run,halt,hlabel⟩
    have he : t = (t-(k+1)+1)+k := by omega
    rw [he,observe_runs run,observe,halt]
    exact hlabel

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamOpcode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.RAMTape

variable {v w p r k m : ℕ}

/-- A typed exit tells the enclosing processor which continuation and old-word probes to run. -/
inductive Exit (p r m : ℕ) where
  | native (action : ISA.Callback p r)
  | sign (negative : Bool) (next : Fin p)
  | call (routine : Fin m) (address length : Fin r) (next : Fin p)
  deriving DecidableEq, Fintype

/-- A dynamically selected subroutine reaches the same typed callback as a literal
routine number. An invalid identifier rejects before any private choice or probe. -/
def selectedExit (id : Option (Fin m)) (address length : Fin r) (next : Fin p) : Exit p r m :=
  id.elim (.native .reject) (fun j => .call j address length next)

/-- The semantics of the physical exit after arithmetic register preparation. -/
def Exit.action (macros : Macros w m) (s : LogConfig w p r) : Exit p r m → TeamRAM.Instr w (State w p r)
  | .native cb => nativeAction (cb.action s)
  | .sign b next => .localStep ⟨next, s.reg⟩ (if b then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) ⟨next, s.reg⟩

/-- The typed exit and the bank prepared before the external word or choice is obtained. -/
def prepare (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) : Exit p r m × LogConfig w p r :=
  match P.tag s.pc with
  | .native => let i := P.base.code s.pc
               if enabled i s then
                 (.native (ISA.exitFor i ((ISA.jumpTest i s.logged).getD false)), ISA.post i pub s.logged)
               else (.native .reject, s.logged)
  | .sign b next => (.sign b next, s.logged)
  | .call j a l next => (.call j a l next, s.logged)
  | .callReg idReg a l next => (selectedExit (TeamOpcodeSelect.select m (s.reg idReg).val) a l next,s.logged)

/-- The word-level dispatcher obtains precisely the next adaptive instruction, with no
prior access to the unknown word returned by a shared-memory load. -/
theorem prepare_action (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) (macros : Macros w m) :
    (prepare P pub s).1.action macros (prepare P pub s).2 = P.fetch pub macros s := by
  cases h : P.tag s.pc with
  | native =>
    by_cases he : enabled (P.base.code s.pc) s = true
    · simp only [prepare, Program.fetch, h, he, ↓reduceIte, Exit.action, ISA.callback_action]
    · simp [prepare, Program.fetch, h, he, Exit.action, nativeAction, ISA.Callback.action]
  | sign b j => simp [prepare, Program.fetch, h, Exit.action, State.logged]
  | call j a l q => simp [prepare, Program.fetch, h, Exit.action, State.logged]

  | callReg idReg a l next =>
    cases hs : TeamOpcodeSelect.select m (s.reg idReg).val <;>
      simp [prepare,Program.fetch,h,hs,selectedExit,Exit.action,nativeAction,ISA.Callback.action,State.logged]

end TeamOpcode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutputProduct
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

/-- The field accumulator uses one of finitely many control states. Its numbering
works for fields in any type universe. -/
abbrev ProductState (Q : Type) (F : Type*) [Fintype F] := Q × Fin (Fintype.card F)

/-- Each transition carries its running product into the following control label. -/
noncomputable def productCode (c : StackCode K Q) (factor : Q → F) : StackCode K (ProductState Q F) :=
  fun x => (c x.1).rename id
    (fun q => (q, Fintype.equivFin F ((Fintype.equivFin F).symm x.2 * factor x.1)))

/-- The last instruction's factor and terminal output are included at an accepting halt. -/
noncomputable def productOutput (factor terminal : Q → F) (x : ProductState Q F) : F :=
  (Fintype.equivFin F).symm x.2 * factor x.1 * terminal x.1

variable [Fintype K] [Fintype Q]

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortStartup
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStartup

/-- Registers for the site address width, slot count, logarithm calculation, row width, and
remaining phase count. -/
inductive Port where | address | slots | copy | tmp | rowWidth | remaining
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

def counts (d N copy h rem : ℕ) : Tally.State Port
  | .address => d
  | .slots => N
  | .copy => copy
  | .rowWidth => h
  | .remaining => rem
  | .tmp => 0

/-- Encode the supplied dimensions, working copy, row width, and remaining phase count as unary
stacks. -/
def bank (d N copy h rem : ℕ) : Stacks Port := Tally.encode (counts d N copy h rem)

def copyAdd (src dst : Port) : FiniteRoutine Port :=
  FiniteRoutine.ofRoutine (Tally.copyAdd src dst Port.tmp)

def logPorts : CeilLog.Port → Port
  | .src => .copy
  | .tmp => .tmp
  | .out => .rowWidth

def rowWidth : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (CeilLog.code 1) logPorts .scan (· == .done)

/-- A fixed control, with the slot count and both widths held on actual stacks. -/
def routine : FiniteRoutine Port :=
  (((copyAdd .slots .copy).followedBy rowWidth).followedBy
    (copyAdd .rowWidth .remaining)).followedBy (copyAdd .address .remaining)

/-- Number of startup steps for copying the slot count, computing its ceiling binary logarithm,
and assembling the phase count. -/
def cost (d N : ℕ) : ℕ := (5*N+2)+CeilLog.cost 1 N+(5*Nat.clog 2 N+2)+(5*d+2)

/-- Two temporary sorter startup stacks for the slot-count copy and the logarithm calculation. -/
inductive Scratch where | copy | tmp
  deriving DecidableEq

instance : Fintype Scratch := derive_fintype% _

set_option synthInstance.maxSize 1024

end RAMTape.SortStartup

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutputSelect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {Q Γ : Type} {m : ℕ}

/-- Native field return can depend on the final control, scanned symbols, and sign flag. -/
abbrev Return (Q Γ F : Type*) (m : ℕ) := Q → (Fin m → Γ) → Bool → F

variable {K S : Type} [DecidableEq K] {k : ℕ}

end FieldSelect

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Embed an address expression under a fresh innermost lexical counter. -/
def NatExpr.weaken : NatExpr → NatExpr
  | .lit n => .lit n
  | .index d => .index (d+1)
  | .add a b => .add a.weaken b.weaken
  | .mul a b => .mul a.weaken b.weaken
  | .sub a b => .sub a.weaken b.weaken

@[simp] theorem NatExpr.eval_weaken (a : NatExpr) (k : ℕ) (e : List ℕ) :
    a.weaken.eval (k :: e) = a.eval e := by
  induction a <;> simp [weaken, eval, *]

/-- Move a Boolean test under one new lexical loop, without changing its bank reads. -/
def Term.weaken : Term → Term
  | .lit b => .lit b
  | .wire a => .wire a.weaken
  | .paramBit a i => .paramBit a.weaken i.weaken
  | .not a => .not a.weaken
  | .and a b => .and a.weaken b.weaken
  | .or a b => .or a.weaken b.weaken

@[simp] theorem Term.eval_weaken (a : Term) (k : ℕ) (e : List ℕ) (bank : ℕ → Bool) :
    a.weaken.eval (k :: e) bank = a.eval e bank := by
  induction a <;> simp [weaken, eval, *]

namespace Prefix

/-- Address of a single Boolean prefix flag in a symbolic row and column. -/
def flagTerm (base cap : ℕ) (i k : NatExpr) : Term :=
  .wire (.add (.add (.lit base) (.mul i (.lit (cap+1)))) k)

@[simp] theorem eval_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (flagTerm base cap i k).eval e bank = bank (address base cap (i.eval e) (k.eval e)) := rfl

/-- Initialization of the entire zero-prefix row from a single descriptor body. -/
def initGen (base cap : ℕ) : Stmt :=
  let f := flagTerm base cap (.lit 0) (.index 0)
  .loop (.lit (cap+1)) (.ifEq (.index 0) (.lit 0) f.guard f.not.guard)

/-- Compare one next-row flag to the selected preceding candidate. -/
def rowTest (base cap : ℕ) (i k : NatExpr) (m : Term) (prior : Term) : Term :=
  (flagTerm base cap (.add i (.lit 1)) k).equal
    (.or (.and m.not (flagTerm base cap i k)) (.and m prior))

/-- Verify one row at a symbolic prefix index; only the match predicate for this
one occurrence is embedded, independent of the number of preceding occurrences. -/
def stepGen (base cap : ℕ) (i : NatExpr) (m : Term) : Stmt :=
  let j := i.weaken
  let t := m.weaken
  let k := NatExpr.index 0
  .loop (.lit (cap+1)) (.ifEq k (.lit 0)
    (rowTest base cap j k t (.lit false)).guard
    (rowTest base cap j k t (flagTerm base cap j (.sub k (.lit 1)))).guard)

/-- The complete two-loop check with a caller-supplied match predicate. -/
def generator (base copies cap : ℕ) (matched : NatExpr → Term) : Stmt :=
  .seq (initGen base cap) (.loop (.lit copies) (stepGen base cap (.index 0) (matched (.index 0))))

open scoped Classical

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSweep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A single public descriptor referencing a one-copy site description. -/
structure BoxBlock where
  /-- Base index of the first copy in the original bank. -/
  base : ℕ
  /-- Number of co-located copies. -/
  copies : ℕ
  /-- Distance between the banks of consecutive copies. -/
  stride : ℕ
  /-- Original private one-copy factor records. -/
  factors : List Factor

/-- Resolve each sparse site reference once, in record order. -/
def Directory.blocks (D : Directory) : List BoxBlock :=
  D.records.filterMap fun r => match r with
    | .box id base copies stride => some ⟨base, copies, stride, D.boxes.getD id []⟩
    | _ => none

/-- Ordered factor occurrences in one block. -/
def BoxBlock.visits (b : BoxBlock) : List Occurrence :=
  (List.range b.copies).flatMap fun i => b.factors.map (fun f => ⟨f, b.base + i * b.stride, i⟩)

/-- Compiled actions can update guard and sign while preserving the original value bank. -/
def Acts (s : Stmt) (e : List ℕ) (step : (ℕ → Bool) → Flags → Flags) : Prop :=
  ∀ ops f v, value (s.expand e ++ ops) f v = value ops (step (lookup v) f) v

/-- A factor body takes the global occurrence number, copy base, and copy number. -/
abbrev FactorBody := Factor → NatExpr → NatExpr → NatExpr → Stmt

/-- Store each one-copy factor fragment once, inside the copy loop. -/
def BoxBlock.fragment (b : BoxBlock) (start : ℕ) (body : FactorBody) : Stmt :=
  let i := NatExpr.index 0
  let off := NatExpr.add (.lit b.base) (.mul i (.lit b.stride))
  let row := NatExpr.add (.lit start) (.mul i (.lit b.factors.length))
  .loop (.lit b.copies) (sequence (b.factors.zipIdx.map fun fj => body fj.1 (.add row (.lit fj.2)) off i))

/-- Compact traversal over public box descriptors, retaining consecutive global occurrence numbers. -/
def sweep (body : FactorBody) : List BoxBlock → ℕ → Stmt
  | [], _ => .nil
  | b :: bs, start => .seq (b.fragment start body) (sweep body bs (start + b.copies * b.factors.length))

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

/-- Private Boolean flags indexed by term, prefix length and candidate occurrence count. -/
abbrev Flags := ℕ → ℕ → ℕ → Bool

/-- Size of the allocated flag block. -/
def auxSize (copies terms : ℕ) := terms * ((copies+1)*(copies+1))

/-- Row-major origin for one term's private prefix table. -/
def termBase (base copies term : ℕ) := base + term * ((copies+1)*(copies+1))

/-- The labelled bit table viewed inside the physical value stack. -/
def bankFlags (bank : ℕ → Bool) (base copies : ℕ) : Flags := fun t i k =>
  bank (address (termBase base copies t) copies i k)

/-- Match sequence for a single label in the fixed selector word. -/
def selects (bank : ℕ → Bool) (s : Port) (w t i : ℕ) := decide (label bank s w i = t)

/-- Initialization, transitions and final value for an advertised term count. -/
def CountCheck (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w t advertised : ℕ)
    (flags : Flags) : Prop :=
  Valid copies copies (selects bank s w t) (flags t) ∧
    advertised ≤ copies ∧ flags t copies advertised = true

/-- A selected copy uses the unique active prefix-count flag to compare its
original and compact cable lanes. -/
def RouteCheck (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w terms : ℕ) (flags : Flags) (r : Route) : Prop :=
  r.term < terms ∧ ∀ i < copies, ∀ k ≤ copies, ∀ lane < r.lanes,
    label bank s w i = r.term → flags r.term i k = true →
      bank (r.original.atBit i lane) = bank (r.compact.atBit k lane)

/-- Denotation of the compiled checker, including its auxiliary flags. -/
def Accept (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (flags : Flags) : Prop :=
  (∀ i < copies, label bank s w i < hist.length) ∧
  (∀ t : Fin hist.length, CountCheck bank copies s w t.val hist[t] flags) ∧
  ∀ r ∈ routes, RouteCheck bank copies s w hist.length flags r

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open scoped Classical

/-- Conjunctive compiled test for a proposition about an immutable value bank. -/
def Tests (s : Stmt) (e : List ℕ) (P : (ℕ → Bool) → Prop) : Prop :=
  Checks s e fun bank => decide (P bank)

/-- Data-bank lookup after the separately guessed auxiliary prefix. -/
def data (off : ℕ) (b : ℕ → Bool) : ℕ → Bool := fun j => b (off+j)

/-- Physical address expression for one original port after the auxiliary prefix. -/
def portExpr (off : ℕ) (p : Port) (i k : NatExpr) := NatExpr.add (.lit off) (p.expr i k)

/-- The selector match test reads its little-endian lanes and checks even the high
bits of the constant term code. -/
def selectTerm (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) : Term :=
  wordIs ((List.range w).map fun k => portExpr off p i (.lit k)) t

/-- Every copy's selector must name one of the actual terms. -/
def rangeGen (off copies : ℕ) (s : Port) (w terms : ℕ) : Stmt :=
  .loop (.lit copies) ((Term.any ((List.range terms).map fun t => selectTerm off s w t (.index 0))).guard)

/-- Generate one auxiliary prefix table and check its final count. An advertised
count beyond the table cap fails immediately. -/
def termGen (base off copies : ℕ) (s : Port) (w t advertised : ℕ) : Stmt :=
  let origin := termBase base copies t
  .seq (generator origin copies copies (selectTerm off s w t))
    ((if advertised ≤ copies then flagTerm origin copies (.lit copies) (.lit advertised) else .lit false).guard)

/-- The one-lane comparison conditional on the selector and its active rank. -/
def laneTest (base off copies : ℕ) (s : Port) (w : ℕ) (r : Route) : Term :=
  let i := NatExpr.index 2
  let k := NatExpr.index 1
  let lane := NatExpr.index 0
  let enabled := (selectTerm off s w r.term i).and (flagTerm (termBase base copies r.term) copies i k)
  enabled.implies ((Term.wire (portExpr off r.original i lane)).equal (.wire (portExpr off r.compact k lane)))

/-- One route record checks each occupied rank/copy pair using the forced flag
at the strictly earlier prefix. Lane comparisons are separate instructions. -/
def routeGen (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) : Stmt :=
  .seq ((Term.lit (decide (r.term < terms))).guard) (.loop (.lit copies)
    (.loop (.lit (copies+1)) (.loop (.lit r.lanes) (laneTest base off copies s w r).guard)))

/-- Full compact descriptor for the private profile tests. -/
def profileGen (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) : Stmt :=
  .seq (rangeGen off copies s w hist.length) (.seq
    (sequence (hist.zipIdx.map fun p => termGen base off copies s w p.2 p.1))
    (sequence (routes.map (routeGen base off copies s w hist.length))))

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse
open CellMacro (stream)

@[simp] theorem Term.nodes_weaken (t : Term) : t.weaken.nodes = t.nodes := by
  induction t <;> simp [weaken,nodes, *]

@[simp] theorem Term.bounded_weaken (t : Term) (e : List ℕ) (k A : ℕ) :
    t.weaken.Bounded (k::e) A ↔ t.Bounded e A := by
  induction t <;> simp [weaken,Bounded, *]

@[simp] theorem Term.nodes_equal (a b : Term) : (a.equal b).nodes = 2*a.nodes+2*b.nodes+5 := by
  simp [equal,nodes]; omega

@[simp] theorem Term.bounded_equal (a b : Term) (e : List ℕ) (A : ℕ) :
    (a.equal b).Bounded e A ↔ a.Bounded e A ∧ b.Bounded e A := by
  simp [equal,Bounded]

/-- Uniform cost of one expression guard in a private program. -/
def guardCost (A N : ℕ) := N*(A+N+20)+5

namespace Prefix

@[simp] theorem nodes_flagTerm (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).nodes = 1 := rfl

@[simp] theorem bounded_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (A : ℕ) :
    (flagTerm base cap i k).Bounded e A ↔ address base cap (i.eval e) (k.eval e) ≤ A := Iff.rfl

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileAux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open scoped Classical
open CellMacro (Op)

/-- Row-major address of each private prefix flag. This is a bijection
onto the entire allocated contiguous auxiliary block. -/
def flagIndex (copies terms : ℕ) :
    (Fin terms × Fin (copies+1) × Fin (copies+1)) ≃ Fin (auxSize copies terms) :=
  ((Equiv.refl (Fin terms)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The single physical vector of all true prefix-count flags. -/
def canonicalAux (bank : ℕ → Bool) (copies terms : ℕ) (s : Port) (w : ℕ)
    (q : Fin (auxSize copies terms)) : Bool :=
  let z := (flagIndex copies terms).symm q
  decide (earlier bank s w z.1.val z.2.1.val = z.2.2.val)

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteTeamContraction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Diagonal Crossing Packing Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]
variable {R r t d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge)

/-- The value of the physical field processors in one team at fixed exterior data. -/
noncomputable def fieldValue [Fintype Edge] (F : Type*) [Field F] [Fintype F]
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (team : Fin (R+1)) : F :=
  ∑ int : Edge → Bool, ∏ j : Fin r, FPath.U F (G.word pin ext int team j)

variable {K Q : Type} [Fintype K] [DecidableEq K] [Fintype Q]

variable {w : ℕ} {S : Type*}

end FieldTeam

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellStackTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.StackTape

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue

variable {K Q : Type} {m : ℕ} [DecidableEq K]

/-- Read the occupied portion of a stack tape, stopping at its first blank. -/
def digits : List (Option Bool) → List Bool
  | [] | none :: _ => []
  | some b :: xs => b :: digits xs

/-- Abstract stack bank seen at an instruction boundary. -/
def values (e : K ≃ Fin m) (t : Fin m → SymbolTape (Option Bool)) : Stacks K :=
  fun k => digits ((t (e k)).head :: (t (e k)).right)

/-- Two native transitions per continuing stack instruction. -/
inductive Control (Q : Type) (m : ℕ) where
  | ready (q : Q)
  | idle (q : Q)
  | write (i : Fin m) (bit : Bool) (q : Q)
  deriving Fintype

abbrev Head (m : ℕ) := Fin m → Option Bool
abbrev Tapes (m : ℕ) := Fin m → SymbolTape (Option Bool)

def stay (q : Control Q m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨q, h, fun _ => none⟩

def seek (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.write i b q, h, Function.update (fun _ => none) i (some false)⟩

def write (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.ready q, Function.update h i (some b), fun _ => none⟩

def pop (f : Option Bool → Q) (i : Fin m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.idle (f (h i)), Function.update h i none, Function.update (fun _ => none) i ((h i).map fun _ => true)⟩

/-- A fixed native private tape table for any signed validator on finitely many named stacks. -/
def table (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool) :
    TapeTable (Control Q m) (Option Bool) m
  | .idle q, h => .one (stay (.ready q) h)
  | .write i b q, h => .one (write q i b h)
  | .ready q, h => match program q with
    | .halt ok => .halt ok (neg q)
    | .goto q' => .one (stay (.idle q') h)
    | .choose l r => .two (stay (.idle l) h) (stay (.idle r) h)
    | .push k b q' => .one (seek q' (e k) b h)
    | .pop k f => .one (pop f (e k) h)

def head (t : Tapes m) : Head m := fun i => (t i).head

end CellMacro.StackTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFieldDecoder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.FieldDecoder

open VPVNP.RAMTape

/-- Self-delimiting binary digits; a zero tag ends the field. -/
def frame : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frame bs

/-- Accumulated magnitude while reading a big-endian field. -/
def magnitude : ℕ → List Bool → ℕ
  | a, [] => a
  | a, b :: bs => magnitude (2*a + b.toNat) bs

/-- Data stack, running unary integer, and doubling scratch. -/
inductive Port where
  | input | count | scratch
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Private parser labels. No input-dependent natural number is carried in the control. -/
inductive Phase where
  | tag | digit | double (b : Bool) | first (b : Bool) | second (b : Bool)
  | restore (b : Bool) | put (b : Bool) | low (b : Bool) | done | reject
  deriving DecidableEq, Fintype

/-- Complete finite stack table of the field reader. -/
def code : StackCode Port Phase
  | .tag => .pop .input fun b => b.elim .reject fun present => if present then .digit else .done
  | .digit => .pop .input fun b => b.elim .reject Phase.double
  | .double b => .pop .count fun v => if v.isSome then .first b else .restore b
  | .first b => .push .scratch true (.second b)
  | .second b => .push .scratch true (.double b)
  | .restore b => .pop .scratch fun v => if v.isSome then .put b else .low b
  | .put b => .push .count true (.restore b)
  | .low b => if b then .push .count true .tag else .goto .tag
  | .done => .halt true
  | .reject => .halt false

/-- Bank at a sweep boundary, with both integer stacks in unary. -/
def bank (bits : List Bool) (count scratch : ℕ) : Stacks Port
  | .input => bits
  | .count => List.replicate count true
  | .scratch => List.replicate scratch true

/-- Exact number of elementary steps for all the binary digits and the terminator. -/
def steps : ℕ → List Bool → ℕ
  | _, [] => 1
  | a, b :: bs => 7*a + 5 + steps (2*a + b.toNat) bs

end CellMacro.FieldDecoder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteNeutralReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape TeamPrivateFragment

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

/-- Every continuing successor of a primitive instruction has the stated property. -/
def AllNext (P : Q → Prop) : StackOp K Q → Prop
  | .goto q | .push _ _ q => P q
  | .pop _ f => ∀ b, P (f b)
  | .choose q r => P q ∧ P r
  | .halt _ => True

omit [DecidableEq K] in
/-- A routine whose labels all lie in a region has no successor outside it. -/
theorem allNext_rename {L R : Type} (P : Q → Prop) (op : StackOp L R) (ports : L → K) (labels : R → Q)
    (h : ∀ z, P (labels z)) : AllNext P (op.rename ports labels) := by
  cases op <;> simp only [AllNext,StackOp.rename,Function.comp_apply] <;> first | exact h _ | exact ⟨h _,h _⟩ | exact fun _ => h _

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPublicWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicWords

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

/-- Input, logical width tally, scratch, and public register stacks. -/
inductive Port (k : ℕ) | input | width | tmp | pub (i : Fin k)
  deriving DecidableEq, Fintype

variable {k w : ℕ}

def onePort (i : Fin k) : SuccessorFields.WordPort → Port k
  | .input => .input | .width => .width | .tmp => .tmp | .out => .pub i

def one (i : Fin k) : FiniteRoutine (Port k) :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (onePort i) .collect (fun q => decide (q = .done))

def read : List (Fin k) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (one i).followedBy (read is)

def loaded (s : Stacks (Port k)) (is : List (Fin k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .input => tail
  | .pub i => if i ∈ is then wordBits (pub i) ++ s (.pub i) else s (.pub i)
  | p => s p

/-- Fixed table for the `k` public register operands of a RAM template. -/
def program (k : ℕ) : FiniteRoutine (Port k) := read (List.finRange k)

/-- Actual public-word bytes embedded in the processor literal. -/
def bytes (pub : Fin k → Word w) : List Bool := (List.finRange k).flatMap (wordBits ∘ pub)

theorem bytes_length (pub : Fin k → Word w) : (bytes pub).length = k*w := by
  simp [bytes, List.length_flatMap, List.map_const', Function.comp_def]

end TeamPublicWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteChoices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteChoices

open TeamPrivateTape TeamPrivateFragment TeamPrivateValue

/-- An unlimited branch supply. Only a finite prefix contributes to a path. -/
abbrev Supply := ℕ → Bool

/-- First `n` choices, in consumption order. -/
def takeBits (s : Supply) (n : ℕ) := List.ofFn fun i : Fin n => s i.val

/-- Supply left to the continuation after a finite segment. -/
def drop (s : Supply) (n : ℕ) : Supply := fun i => s (n+i)

@[simp] theorem prefix_zero (s : Supply) : takeBits s 0 = [] := rfl

@[simp] theorem prefix_length (s : Supply) (n : ℕ) : (takeBits s n).length = n := List.length_ofFn

/-- Consume the first bit before running a continuation on the remaining stream. -/
theorem prefix_succ (s : Supply) (n : ℕ) : takeBits s (n+1) = s 0 :: takeBits (drop s 1) n := by
  rw [takeBits, List.ofFn_succ]
  congr 1
  simp only [takeBits, drop, Fin.val_succ, Nat.add_comm]

@[simp] theorem drop_zero (s : Supply) : drop s 0 = s := by funext i; simp [drop]

/-- Successive shifts of the choice stream add their offsets. -/
theorem drop_drop (s : Supply) (a b : ℕ) : drop (drop s a) b = drop s (a+b) := by
  funext i; simp only [drop, Nat.add_assoc]

variable {Q : Type} {d : ℕ}

/-- Extend any finite replay witness to a supply without changing its consumed bits. -/
def extend (bs : List Bool) : Supply := fun i => bs[i]?.getD false

end TeamSiteChoices

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Address of an oriented pair entry in a row-major public table. -/
def pairAddress (out first second teams base : Reg) : Code := .block [
  .binary .mul out first teams, .binary .add out out second, .binary .add out out base]

/-- Address of a three-index entry in a row-major public table. -/
def tripleAddress (out first second third teams base : Reg) : Code := .block [
  .binary .mul out first teams, .binary .add out out second, .binary .mul out out teams,
  .binary .add out out third, .binary .add out out base]

/-- Address of one two-hop leg. Inputs are endpoint, relay, opposite endpoint
and local quotient in registers 32–35. The calling team may be either endpoint
of the physical block. Register 48 is the returned word address. -/
def legAddress : Code := .block [
  readFrame 36 62 63 0, readFrame 37 62 63 1, readFrame 40 62 63 5,
  readFrame 41 62 63 18, readFrame 42 62 63 17,
  tripleAddress 46 32 33 34 37 42, .load 31 46, .binary .add 31 31 35,
  .binary .add 31 31 40,
  .ifLt 33 32 (.block [pairAddress 46 33 32 37 41, .load 47 46, .binary .add 31 31 47]) .nop,
  .ifEq 36 32 (.copy 30 33) (.copy 30 32), physicalAddress]

/-- Fixed-word code for the ordinal skip at one endpoint. -/
def skipRegister (value missing one : Reg) : Code :=
  .ifLt value missing .nop (.binary .add value value one)

/-- Endpoint-side address of ordinal `j` in the unordered demand list to the
partner team. Input registers are 30 (other endpoint) and 31 (ordinal).
The result is in register 48. Registers 0–29 are preserved. -/
def endpointAddress : Code := .block [
  readFrame 32 62 63 0, readFrame 37 62 63 1, .copy 34 30,
  .constant 51 1, .constant 52 2, .binary .sub 53 37 52,
  .binary .div 35 31 53, .binary .mod 33 31 53,
  .ifLt 32 34 (.block [skipRegister 33 32 51, skipRegister 33 34 51])
    (.block [skipRegister 33 34 51, skipRegister 33 32 51]),
  legAddress]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISANatural
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Integer results of the five unsigned address arithmetic operations. -/
def addressOp : BinaryOp → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | _, _, _ => 0

/-- Natural interpretation of a loop-free read-only fragment. Its bounds
are checked separately by `Code.safeReadOnly`. -/
def Code.evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) : Code → (Reg → ℕ) → Reg → ℕ
  | .nop, s => s
  | .constant d v, s => Function.update s d v.val
  | .publicWord d i, s => Function.update s d (pub i)
  | .copy d i, s => Function.update s d (s i)
  | .binary op d x y, s => Function.update s d (addressOp op (s x) (s y))
  | .load d a, s => Function.update s d (mem (s a))
  | .seq a b, s => b.evalNat pub mem (a.evalNat pub mem s)
  | .ifLt x y a b, s => if s x < s y then a.evalNat pub mem s else b.evalNat pub mem s
  | .ifEq x y a b, s => if s x = s y then a.evalNat pub mem s else b.evalNat pub mem s
  | _, s => s

/-- Numeric readings of a finite word array. -/
def readings {ι : Type*} {w : ℕ} (s : ι → Word w) (i : ι) : ℕ := (s i).val

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionISA
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

namespace Transmission

/-- Place the current bit at the same offset in one of the cell input arrays. -/
def writeBit (dest : Reg) : Code := .seq (.binary .add 17 dest 16) (.store 17 19)

/-- Fetch the origin's actual literal or prepared substituted pin bit. -/
def sourceBit : Code := .seq (.binary .add 17 12 16) (.load 19 17)

/-- Locally shared variables are unconstrained by physical links. Guess once, then fill both
slots from the same register. -/
def localShared : Code := .block [
  .choose (.copy 19 1) (.copy 19 2), writeBit 13, writeBit 14]

/-- When the delivery's two teams coincide, read the source directly. -/
def localData : Code := .seq sourceBit (writeBit 14)

/-- Call the physical address calculation for this range's current bit. -/
def endpoint (peer : Reg) : Code := .block [
  .copy 30 peer, .binary .add 31 15 16, endpointAddress]

/-- Copy a bit of the actual physical endpoint to a local consumer. -/
def receive (peer dest : Reg) : Code := .block [endpoint peer, .load 19 48, writeBit dest]

/-- A remote origin checks its data against the value supplied on the actual link. -/
def send : Code := .block [endpoint 10, .load 20 48, sourceBit, .ifEq 19 20 .nop .reject]

end Transmission

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Addressed update at the current offset within a destination interval. -/
def write (s : Bank w) (m : Memory w) (dest : Reg) (bit : Word w) : Memory w :=
  Function.update m (s dest + s 16).val bit

/-- Extract the native address computed by the read-only endpoint code. -/
def endpointNat (peer : Reg) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : ℕ :=
  (endpoint peer).evalNat (readings pub) (readings m) (readings s) 48

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

@[simp] theorem NatExpr.mass_weaken (a : NatExpr) : a.weaken.mass = a.mass := by
  induction a <;> simp [weaken,mass, *]

@[simp] theorem Term.mass_weaken (a : Term) : a.weaken.mass = a.mass := by
  induction a <;> simp [weaken,mass, *]

@[simp] theorem Term.mass_equal (a b : Term) : (a.equal b).mass = 2*a.mass+2*b.mass+5 := by
  simp [equal,mass]; omega

@[simp] theorem Term.mass_any (xs : List Term) : (Term.any xs).mass = (xs.map Term.mass).sum+xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.mass] at ih ⊢; omega

namespace Prefix

@[simp] theorem mass_flagTerm (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).mass = 6+i.mass+k.mass := by
  simp [flagTerm,Term.mass,NatExpr.mass]; omega

end Prefix

namespace Profile

open Prefix

theorem mass_wordIs («as» : List NatExpr) (j D : ℕ) (h : ∀ a ∈ «as», a.mass ≤ D) :
    (wordIs «as» j).mass ≤ (10+2*D)*«as».length+1 := by
  induction «as» generalizing j with
  | nil => simp [wordIs,Term.mass]
  | cons a «as» ih =>
    have he := ih (j/2) (fun b hb => h _ (.tail _ hb))
    have hf := h a List.mem_cons_self
    simp only [wordIs,Term.mass,Term.mass_equal,List.length_cons,Nat.mul_succ]; omega

end Profile
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCompactFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every literal and lexical counter embedded in the Boolean test fits in the
given numerical bound. This measures syntax before private expansion. -/
def Term.Fields (M : ℕ) : Term → Prop
  | .lit _ => True
  | .wire a => a.field ≤ M
  | .paramBit a b => a.field ≤ M ∧ b.field ≤ M
  | .not a => a.Fields M
  | .and a b | .or a b => a.Fields M ∧ b.Fields M

@[simp] theorem Term.fields_equal (a b : Term) (M : ℕ) : (a.equal b).Fields M ↔ a.Fields M ∧ b.Fields M := by
  simp [equal,Fields]

namespace Prefix

theorem flag_fields (base cap : ℕ) (i k : NatExpr) {M : ℕ} (hb : base ≤ M) (hc : cap+1 ≤ M)
    (hi : i.field ≤ M) (hk : k.field ≤ M) : (flagTerm base cap i k).Fields M := by
  simp [flagTerm,Term.Fields,NatExpr.field,hb,hc,hi,hk]

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- All three integer fields in a port are bounded by the cell's expanded size. -/
def PortBound (M : ℕ) (p : CellSparse.Port) := p.base ≤ M ∧ p.copyStride ≤ M ∧ p.laneStride ≤ M

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuardsBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Numeric fields affecting work in one public record. A box presence test
only checks its directory index, independently of its eventual contents. -/
def Record.GuardBound (M : ℕ) : Record → Prop
  | .zero c l p => c ≤ M ∧ l ≤ M ∧ Profile.PortBound M p
  | .equal c l p q => c ≤ M ∧ l ≤ M ∧ Profile.PortBound M p ∧ Profile.PortBound M q
  | .box .. => True
  | .profile c s w h rs => c ≤ M ∧ w ≤ M ∧ h.length ≤ M ∧ rs.length ≤ M ∧ Profile.PortBound M s ∧
      ∀ r ∈ rs, r.term ≤ M ∧ r.lanes ≤ M ∧ Profile.PortBound M r.original ∧ Profile.PortBound M r.compact

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileBinarySize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

theorem wordIs_fields («as» : List NatExpr) (j B : ℕ) (h : ∀ a ∈ «as», a.field ≤ B) :
    (wordIs «as» j).Fields B := by
  induction «as» generalizing j with
  | nil => trivial
  | cons a «as» ih =>
    exact ⟨(Term.fields_equal ..).mpr ⟨h _ List.mem_cons_self,trivial⟩,ih _ (fun j hj => h _ (.tail _ hj))⟩

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSweepCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Total mass for one sweep with a static node budget for each local factor. -/
def sweepMass (w : Factor → ℕ) (bs : List BoxBlock) : ℕ :=
  (bs.map fun b => 4 + b.factors.length + (b.factors.map w).sum).sum + 1

/-- Numeric literals introduced by the box header and the starting row number, before
any local factor-specific checks. -/
def BoxBlock.HeaderBound (b : BoxBlock) (M : ℕ) : Prop :=
  b.base ≤ M ∧ b.stride ≤ M ∧ b.copies ≤ M ∧ b.factors.length ≤ M

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FinitePrivateReturnTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open TeamPrivateTape TeamPrivateValue
variable {Q Γ : Type} {F : Type*} {m g : ℕ}

/-- Observe the field output of a native finite-alphabet routine on exactly its
consumed choices. The halt uses one clock tick. -/
def nativeReturn (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m) :
    ℕ → Q → (Fin m → SymbolTape Γ) → List Bool → Option F
  | 0, _, _, _ => none
  | t+1, q, ts, bits => match P q (fun i => (ts i).head) with
    | .halt ok sign => if ok && bits.isEmpty then some (w q (fun i => (ts i).head) sign) else none
    | .one c => nativeReturn P blank w t c.next (c.apply blank ts) bits
    | .two l h => match bits with
      | [] => none
      | b :: tail => let c := if b then h else l; nativeReturn P blank w t c.next (c.apply blank ts) tail

variable [Field F] [Fintype F]

end FieldSelect

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

/-- The team number and bounds of the directory scan. -/
structure Frame where
  /-- Number identifying the current team. -/
  team : ℕ
  /-- First word of the three-word directory. -/
  base : ℕ
  /-- Number of directory rows. -/
  count : ℕ

/-- Address of the owner column of the indexed row. -/
def Frame.address (f : Frame) (i : ℕ) := i * 3 + f.base

/-- The two argument columns of row `i` determine the precise burst that is charged. -/
def Frame.burst {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) : TeamTranscript.Action (Word w) :=
  .burst (m (f.address i + 1)).val (m (f.address i + 2)).val

/-- A private path carries its complete choice string and its integer sign. -/
abbrev Outcome := List Bool × TeamRAM.Sign

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpointHalt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamTapeHandoff TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

/-- Acceptance of a propagated halt, including the global clock check. The last processor
has no successor link to test. -/
def haltValid (last : Bool) (r : ℕ) (elapsed limit : Word w) (candidate : List Bool) : Bool :=
  decide (elapsed ≤ limit ∧ (last = true ∨ (Frame.accepted elapsed : Frame w r).bits = candidate))

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Physical dimensions and addresses used in the pin loops. -/
structure Layout where
  /-- Calling team number. -/
  team : ℕ
  /-- Number of teams in the layout. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Bit width of a literal field. -/
  literal : ℕ
  /-- Bit width of a link field. -/
  link : ℕ
  /-- Number of genuine index bits. -/
  width : ℕ
  /-- Base of the substituted array. -/
  ibase : ℕ
  /-- Base of the copied live index. -/
  hbase : ℕ
  /-- Base of the public reference index. -/
  starbase : ℕ

/-- Distance to the second literal field within a processor. -/
def Layout.offset (L : Layout) : ℕ := L.literal + (L.teams - 1) * L.link

/-- Physical distance between successive processors. -/
def Layout.stride (L : Layout) : ℕ := L.offset + L.literal

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

/-- The five nonempty roles for a team in a range. -/
inductive Role where
  | sharedHere | dataHere | sendData | receiveA | receiveB
  deriving DecidableEq

/-- Fixed bit code selected for each role. -/
def Role.bitCode : Role → Code
  | .sharedHere => localShared
  | .dataHere => localData
  | .sendData => send
  | .receiveA => receive 10 13
  | .receiveB => receive 9 14

/-- The expected memory update for one physical bit. Only the co-located shared case
takes a free bit; sendData is a check and changes no memory. -/
def Role.output (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (b : Bool) : Memory w :=
  match mode with
  | .sharedHere => let v := if b then s 1 else s 2; write s (write s m 13 v) 14 v
  | .dataHere => write s m 14 (m (s 12+s 16).val)
  | .sendData => m
  | .receiveA => write s m 13 (m (endpointNat 10 pub s m))
  | .receiveB => write s m 14 (m (endpointNat 9 pub s m))

/-- Expected memory states while processing a range, with the independent local-wire
bits specified by their offset. -/
def rangeMemory (mode : Role) (pub : Arg → Word w) (s : Bank w) (initial : Memory w)
    (bits : ℕ → Bool) : ℕ → Memory w
  | 0 => initial
  | j+1 => mode.output pub (Function.update s 16 (Fin.ofNat _ j)) (rangeMemory mode pub s initial bits j) (bits j)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellStructured
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Structured

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

def push (k : K) (b : Bool) : FiniteRoutine K := .ofRoutine (.push k b)
def pop (k : K) : FiniteRoutine K := .ofRoutine (Q := Unit) ⟨(), fun _ => .pop k fun _ => none⟩

def test (k : K) (empty low high : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popCase k empty.body ((push k false).followedBy low).body
    ((push k true).followedBy high).body)

def loop (k : K) (body : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popLoop k (fun _ => true)
    ((push k false).followedBy body).body ((push k true).followedBy body).body)

/-- Compile any structured deterministic stack procedure into finite named controls. -/
def lower : Program K → FiniteRoutine K
  | .skip => .ret
  | .push k b => push k b
  | .drop k => pop k
  | .transfer a b => .ofRoutine (Routine.popCase a .ret (.push b false) (.push b true))
  | .seq p q => (lower p).followedBy (lower q)
  | .branch k p q r => test k (lower p) (lower q) (lower r)
  | .loop k p => loop k (lower p)

theorem restore_head (s : Stacks K) (k : K) (b : Bool) (l : List Bool)
    (hs : s k = b :: l) :
    (push k b).Runs 1 (Function.update s k l) s := by
  have h := Routine.runs_push k b (Function.update s k l)
  simpa only [push, FiniteRoutine.ofRoutine, Function.update_self, Function.update_idem, ← hs, Function.update_eq_self] using h

theorem test_empty {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    (hs : s k = []) (h : p.Runs t s v) : (test k p q r).Runs (t+1) s v :=
  Routine.runs_popCase_empty _ _ _ _ hs h

theorem test_false {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    {l : List Bool} (hs : s k = false :: l) (h : q.Runs t s v) : (test k p q r).Runs (1+t+1) s v :=
  Routine.runs_popCase_false _ _ _ _ hs ((restore_head _ _ _ _ hs).followedBy h)

theorem test_true {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    {l : List Bool} (hs : s k = true :: l) (h : r.Runs t s v) : (test k p q r).Runs (1+t+1) s v :=
  Routine.runs_popCase_true _ _ _ _ hs ((restore_head _ _ _ _ hs).followedBy h)

theorem loop_empty (k : K) (p : FiniteRoutine K) (s : Stacks K) (hs : s k = []) :
    (loop k p).Runs 1 s s := by
  refine StackRuns.cons (.pop rfl) ?_
  have hu : Function.update s k [] = s := by rw [← hs, Function.update_eq_self]
  simp only [hs, List.head?_nil, List.tail_nil, hu]
  exact .nil ..

theorem loop_cons (k : K) (p : FiniteRoutine K) {s u v : Stacks K} {a d : ℕ}
    {b : Bool} {xs : List Bool} (hs : s k = b :: xs)
    (hp : p.Runs a s u) (hl : (loop k p).Runs d u v) :
    (loop k p).Runs ((1+a)+d+1) s v := by
  let r := (loop k p).body
  have h := (restore_head _ _ _ _ hs).followedBy hp
  cases b with
  | false =>
    have entered := h.link r (Sum.inr ∘ Sum.inl) (some r.entry) (fun _ => rfl)
    refine .cons (.pop rfl) ?_
    simp only [hs, List.head?_cons, List.tail_cons]
    exact entered.trans hl
  | true =>
    have entered := h.link r (Sum.inr ∘ Sum.inr) (some r.entry) (fun _ => rfl)
    refine .cons (.pop rfl) ?_
    simp only [hs, List.head?_cons, List.tail_cons]
    exact entered.trans hl

/-- Every checked structured program evaluation executes as actual elementary stack steps,
with at most two elementary instructions per structured step. -/
theorem run {p : Program K} {s v : Stacks K} {t : ℕ} (h : Eval p s v t) :
    ∃ d ≤ 2*t, (lower p).Runs d s v := by
  induction h with
  | skip => exact ⟨1, by decide, Routine.runs_ret _⟩
  | push => exact ⟨1, by decide, Routine.runs_push ..⟩
  | drop => exact ⟨1, by decide, .cons (.pop rfl) (.nil ..)⟩
  | transfer a b s =>
    cases hs : s a with
    | nil =>
      exact ⟨2, le_rfl, Routine.runs_popCase_empty _ _ _ _ hs
        (by simpa [transfer, hs] using Routine.runs_ret s)⟩
    | cons x xs =>
      cases x
      · exact ⟨2, le_rfl, Routine.runs_popCase_false _ _ _ _ hs
          (by simpa [transfer, hs] using Routine.runs_push b false (Function.update s a xs))⟩
      · exact ⟨2, le_rfl, Routine.runs_popCase_true _ _ _ _ hs
          (by simpa [transfer, hs] using Routine.runs_push b true (Function.update s a xs))⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hr⟩ := ih₁
    obtain ⟨b, hb, hs⟩ := ih₂
    exact ⟨a+b, by omega, hr.followedBy hs⟩
  | branchNone hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨d+1, by omega, test_empty hs hr⟩
  | branchFalse hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨1+d+1, by omega, test_false hs hr⟩
  | branchTrue hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨1+d+1, by omega, test_true hs hr⟩
  | whileNil hs => exact ⟨1, by decide, loop_empty _ _ _ hs⟩
  | whileCons hs _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hr⟩ := ih₁
    obtain ⟨b, hb, ht⟩ := ih₂
    obtain ⟨bit, xs, he⟩ := List.exists_cons_of_ne_nil hs
    exact ⟨(1+a)+b+1, by omega, loop_cons _ _ he hr ht⟩

end CellMacro.Structured

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionExteriorSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP BurstRAM

variable {R r link d : ℕ} {Edge : Type}

/-- Exterior input strings of one processor, obtained from the common assignment
to the unordered direct links in the signed contraction. -/
def exteriorRows (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool) :
    List (List Bool) :=
  List.ofFn fun k : Fin R => List.ofFn fun b : Fin link =>
    links (.inr (blockOf u (u.succAbove k) (u.ne_succAbove k), j, b))

/-- The local team is omitted from the partner list. -/
theorem exteriorRows_count (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool) :
    (exteriorRows u j links).length = R := by simp [exteriorRows]

/-- Every partner contributes a link-width string, even for empty link widths. -/
theorem exteriorRows_width (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool)
    (bs : List Bool) (h : bs ∈ exteriorRows u j links) : bs.length = link := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h
  simp

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionWireScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open TeamScales TeamTapeInputRoute Filter

/-- Physical bucket exponent for doubled read/write slots. -/
abbrev sortExponent (H : ℕ) := Nat.clog 2 (2*H)

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellAddressEvaluator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage

/-- First three bits distinguish literal, index, sum, product and difference. -/
abbrev Header := Bool × Bool × Bool × ℕ × Unary

/-- Fixed-depth layout. The literal field is binary; the lexical variable index is unary. -/
def Layout : ℕ → Type
  | 0 => Header
  | d+1 => Header × (Layout d × Layout d)

instance layoutCoding (d : ℕ) : Coding (Layout d) := by
  induction d with
  | zero => exact inferInstanceAs (Coding Header)
  | succ d ih => exact inferInstanceAs (Coding (Header × (Layout d × Layout d)))

/-- Actual syntactic depth needed for an expression. -/
def depth : NatExpr → ℕ
  | .lit _ | .index _ => 0
  | .add a b | .mul a b | .sub a b => max (depth a) (depth b) + 1

def fields : NatExpr → Header
  | .lit n => (false, false, false, n, ⟨0⟩)
  | .index k => (false, true, false, 0, ⟨k⟩)
  | .add .. => (true, false, false, 0, ⟨0⟩)
  | .mul .. => (true, true, false, 0, ⟨0⟩)
  | .sub .. => (true, true, true, 0, ⟨0⟩)

def children : NatExpr → NatExpr × NatExpr
  | .add a b | .mul a b | .sub a b => (a,b)
  | _ => (.lit 0,.lit 0)

/-- Serialization uses padding only at the fixed syntactic depth of the arithmetic template. -/
def pack : (d : ℕ) → NatExpr → Layout d
  | 0, e => fields e
  | d+1, e => (fields e, pack d (children e).1, pack d (children e).2)

/-- Inputs from a sparse cell fragment and its current loop counters. -/
abbrev Input (d : ℕ) := Layout d × List ℕ

def leaf (h : Header) (env : List ℕ) : ℕ :=
  if h.2.1 then (env.drop h.2.2.2.2.val).headD 0 else h.2.2.2.1

/-- Numeric value read from a padded descriptor and its current lexical counter bank. -/
def eval : (d : ℕ) → Input d → ℕ
  | 0, (h, env) => leaf h env
  | d+1, ((h,l,r), env) =>
    if h.1 then
      let x := eval d (l, env)
      let y := eval d (r, env)
      if h.2.1 then if h.2.2.1 then x-y else x*y else x+y
    else leaf h env

/-- The expression evaluator reads the actual literals and lexical counters at every node. -/
theorem eval_pack {d : ℕ} (e : NatExpr) (env : List ℕ) (hd : depth e ≤ d) :
    eval d (pack d e, env) = e.eval env := by
  induction d generalizing e with
  | zero =>
    cases e <;> simp_all [depth, eval, pack, fields, leaf, NatExpr.eval]
  | succ d ih =>
    cases e <;> simp_all [depth, eval, pack, fields, children, leaf, NatExpr.eval]

theorem nat_sub : Poly (fun a : ℕ × ℕ => a.1-a.2) := by
  apply (Poly.positivePart_poly.comp Poly.natDifference).of_eq
  intro ⟨a,b⟩
  by_cases hab : a < b
  · simp [positivePart, show (a:ℤ)-b < 0 by omega, Nat.sub_eq_zero_of_le hab.le]
  · simp [positivePart, show ¬(a:ℤ)-b < 0 by omega]
    omega

theorem leaf_poly : Poly (fun x : Header × List ℕ => leaf x.1 x.2) := by
  unfold leaf
  apply Poly.cond (by fun_prop) _ (by fun_prop)
  exact (Poly.listGetD (0:ℕ)).comp (show Poly (fun x : Header × List ℕ => (x.1.2.2.2.2,x.2)) by fun_prop)

/-- Concrete stack procedures built from the checked binary arithmetic, list and conditional
programs. The syntactic depth fixes the procedure before the private input is supplied. -/
theorem feasible (d : ℕ) : Poly (eval d) := by
  induction d with
  | zero => exact leaf_poly
  | succ d ih =>
    change Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ =>
      if x.1.1.1 then
        if x.1.1.2.1 then
          if x.1.1.2.2.1 then eval d (x.1.2.1,x.2)-eval d (x.1.2.2,x.2)
          else eval d (x.1.2.1,x.2)*eval d (x.1.2.2,x.2)
        else eval d (x.1.2.1,x.2)+eval d (x.1.2.2,x.2)
      else leaf x.1.1 x.2)
    have hl : Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => eval d (x.1.2.1,x.2)) :=
      ih.comp (by fun_prop)
    have hr : Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => eval d (x.1.2.2,x.2)) :=
      ih.comp (by fun_prop)
    exact Poly.cond (by fun_prop)
      (Poly.cond (by fun_prop) (Poly.cond (by fun_prop) (nat_sub.comp (hl.pair hr))
        (Poly.natMul.comp (hl.pair hr))) (Poly.natAdd.comp (hl.pair hr)))
      (leaf_poly.comp (show Poly (fun x : (Header × (Layout d × Layout d)) × List ℕ => (x.1.1,x.2)) by fun_prop))

/-- The same finite private program runs on all sparse expression/loop environments at this
depth. Its input and output registers are clean, and its cost is polynomial in the binary
description length. -/
theorem machine (d : ℕ) :
    ∃ (p : Procedure (Coding.code : Input d → List Bool) Nat.bits (eval d)),
    ∀ (e : NatExpr) (env : List ℕ), depth e ≤ d →
      ∃ t ≤ 2*p.bound.eval ((Coding.code (pack d e,env)).length+1),
        (Structured.lower p.program).Runs t (single p.input (Coding.code (pack d e,env)))
          (single p.output (e.eval env).bits) := by
  obtain ⟨p⟩ := feasible d
  refine ⟨p, fun e env hd => ?_⟩
  obtain ⟨t, ht, h⟩ := p.correct (pack d e, env)
  obtain ⟨k, hk, hr⟩ := Structured.run h
  rw [eval_pack e env hd] at hr
  exact ⟨k, hk.trans (Nat.mul_le_mul_left _ ht), hr⟩

end CellMacro.Address

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFragments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape

/-- Caller-visible input, enclosing loop environment and reversed output bitstream. -/
inductive IO where
  | row | env | out
  deriving DecidableEq

instance : Fintype IO := derive_fintype% _

/-- Values at the three public call-boundary ports. -/
def io (row env out : List Bool) : Stacks IO
  | .row => row
  | .env => env
  | .out => out

/-- A returning finite routine with private work registers beyond its call-boundary ports. -/
structure Fragment (K : Type) where
  /-- Scratch names local to this routine, fixed independently of the input. -/
  Scratch : Type
  /-- Only finitely many work stacks are allocated. -/
  [finite : Fintype Scratch]
  /-- Work stack names can be compared. -/
  [decEq : DecidableEq Scratch]
  /-- Actual elementary instruction table of the routine. -/
  body : FiniteRoutine (K ⊕ Scratch)

attribute [instance] Fragment.finite Fragment.decEq

namespace Fragment

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- At entry and normal return every private scratch stack is empty. -/
abbrev bank (r : Fragment K) (s : Stacks K) : Stacks (K ⊕ r.Scratch) := Sum.elim s (fun _ => [])

/-- Actual deterministic instruction sequence of one call, preserving scratch cleanliness. -/
abbrev Runs (r : Fragment K) (n : ℕ) (s u : Stacks K) := r.body.Runs n (r.bank s) (r.bank u)

/-- Expose an ordinary returning routine on all its existing ports. -/
def plain (f : FiniteRoutine K) : Fragment K where
  Scratch := Empty
  body := f.onPorts Sum.inl

/-- Rename public ports to selected registers of a larger caller. -/
def mount (r : Fragment K) (ports : K → L) : Fragment L where
  Scratch := r.Scratch
  body := r.body.onPorts (Sum.map ports id)

/-- Sequence two fragments with disjoint scratch spaces and common call-boundary ports. -/
def seq (a b : Fragment K) : Fragment K where
  Scratch := a.Scratch ⊕ b.Scratch
  body := (a.body.onPorts (Sum.map id Sum.inl)).followedBy (b.body.onPorts (Sum.map id Sum.inr))

end Fragment

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryTyped
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Typed

open ExactQuantumFactoring.BitStackProgram

/-- Encodings of repeated scalar fields and Boolean table entries. -/
abbrev naturals := listCode Nat.bits
/-- Boolean table entry list encoding. -/
abbrev booleans := listCode Procedure.boolCode

/-- Internal triple for a port. -/
def portFields (p : Port) : ℕ × ℕ × ℕ := (p.base,p.copyStride,p.laneStride)

/-- Bit-stack tuple encoding of the physical port. -/
def port (p : Port) := prodCode Nat.bits (prodCode Nat.bits Nat.bits) (portFields p)

/-- Internal tuple for a profile route. -/
def routeFields (r : Route) : ℕ × ℕ × Port × Port := (r.term,r.lanes,r.original,r.compact)

/-- Bit-stack tuple encoding of a compact route. -/
def route (r : Route) := prodCode Nat.bits (prodCode Nat.bits (prodCode port port)) (routeFields r)

/-- Right-associated tagged union of the four private factor payloads. -/
abbrev FactorFields := (List ℕ × List Bool) ⊕ (List ℕ × List Bool) ⊕ (List ℕ × List ℕ) ⊕ (ℕ × Port)

/-- Tags for Boolean, sign, gadget, and unary-position factors, respectively. -/
def factorFields : Factor → FactorFields
  | .truth ws rs => .inl (ws,rs)
  | .sign ws rs => .inr (.inl (ws,rs))
  | .gadget ws rs => .inr (.inr (.inl (ws,rs)))
  | .unary i p => .inr (.inr (.inr (i,p)))

/-- Bit-stack encoding used for a private one-copy factor. -/
def factor (f : Factor) := sumCode (prodCode naturals booleans) (sumCode (prodCode naturals booleans)
  (sumCode (prodCode naturals naturals) (prodCode Nat.bits port))) (factorFields f)

/-- Right-associated tagged union of the four sparse public record payloads. -/
abbrev RecordFields := (ℕ × ℕ × Port) ⊕ (ℕ × ℕ × Port × Port) ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕
  (ℕ × Port × ℕ × List ℕ × List Route)

/-- Tags for zero, equality, site-box, and profile records, respectively. -/
def recordFields : Record → RecordFields
  | .zero c l p => .inl (c,l,p)
  | .equal c l p q => .inr (.inl (c,l,p,q))
  | .box id base c stride => .inr (.inr (.inl (id,base,c,stride)))
  | .profile c p w h rs => .inr (.inr (.inr (c,p,w,h,rs)))

/-- Bit-stack encoding of an individual public sparse record. -/
def record (r : Record) := sumCode (prodCode Nat.bits (prodCode Nat.bits port))
  (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode port port)))
    (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits)))
      (prodCode Nat.bits (prodCode port (prodCode Nat.bits (prodCode naturals (listCode route))))))) (recordFields r)

/-- Typed encoding of the boxes, records and reported subtotal bit addresses. -/
def directory (D : Directory) := prodCode (listCode (listCode factor))
  (prodCode (listCode record) (listCode naturals)) (D.boxes,D.records,D.reportedCounts)

/-- Internal typed input for the physical private validator compiler. -/
def input : ℕ × Directory → List Bool := prodCode Nat.bits directory

end CellSparse.Packet.Typed

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f g : A → B}

/-- A clean execution of a procedure on one particular encoded input. -/
abbrev Ticks (p : Procedure ea eb f) (a : A) (t : ℕ) : Prop :=
  Runs p.program (singletonStore p.input (ea a)) (singletonStore p.output (eb (f a))) t

theorem exists_ticks (p : Procedure ea eb f) (a : A) : ∃ t, Ticks p a t := by
  obtain ⟨t,_,ht⟩ := p.runs a
  exact ⟨t,ht⟩

/-- Actual number of finite-program transitions on this specific input. -/
noncomputable def cost (p : Procedure ea eb f) (a : A) : ℕ := by
  classical
  exact Nat.find (exists_ticks p a)

/-- The input-specific clock always comes with a clean operational derivation. -/
theorem ticks_cost (p : Procedure ea eb f) (a : A) : Ticks p a (cost p a) := by
  classical
  exact Nat.find_spec (exists_ticks p a)

/-- Any derived operational run is an upper bound for the input-specific clock. -/
theorem cost_le_of_ticks (p : Procedure ea eb f) {a : A} {t : ℕ} (h : Ticks p a t) : cost p a ≤ t := by
  classical
  exact Nat.find_min' (exists_ticks p a) h

/-- The declared worst-case polynomial remains available for genuinely small primitive inputs. -/
theorem cost_le_bound (p : Procedure ea eb f) (a : A) : cost p a ≤ p.bound.eval (ea a).length := by
  obtain ⟨t,ht,run⟩ := p.runs a
  exact (cost_le_of_ticks p run).trans ht

/-- Reuse the identical finite program on a single specified argument. The polynomial
certificate is the constant true time of this input. This permits reusing checked wrapper
bounds locally while charging the actual length of every intermediate word. -/
noncomputable def atInput (p : Procedure ea eb f) (a : A) :
    Procedure (fun _ : Unit => ea a) (fun _ : Unit => eb (f a)) (id : Unit → Unit) where
  K := p.K
  finiteK := p.finiteK
  decideK := p.decideK
  input := p.input
  output := p.output
  program := p.program
  bound := Polynomial.C (cost p a)
  runs _ := ⟨cost p a, by simp, ticks_cost p a⟩

/-- Rewriting the denotation leaves the installed procedure and exact clock untouched. -/
@[simp] theorem cost_congrFun (p : Procedure ea eb f) (h : ∀ a, f a = g a) (a : A) :
    cost (p.congrFun h) a = cost p a := by
  apply le_antisymm
  · apply cost_le_of_ticks
    change Runs p.program _ (singletonStore p.output (eb (g a))) _
    rw [← h a]
    exact ticks_cost p a
  · apply cost_le_of_ticks
    have ht := ticks_cost (p.congrFun h) a
    change Runs p.program _ (singletonStore p.output (eb (g a))) _ at ht
    rwa [← h a] at ht

/-- The actual word produced by the first procedure is what the composition copies.
All other transition counts add. -/
theorem cost_comp {C : Type} {ec : C → List Bool} {g : B → C} (q : Procedure eb ec g)
    (p : Procedure ea eb f) (a : A) :
    cost (q.comp p) a ≤ cost q (f a) + (4*(eb (f a)).length+2) + cost p a := by
  have hp := (ticks_cost p a).relabel (joinLeft p.K q.K) (fun _ => [])
  have hq := (ticks_cost q (f a)).relabel (joinRight p.K q.K) (fun _ => [])
  simp only [overlay_singleton] at hp hq
  have move := moveWord_runs (K := p.K ⊕ (q.K ⊕ Unit)) (Sum.inl p.output) (Sum.inr (Sum.inl q.input))
    (Sum.inr (Sum.inr ())) (by simp) (by simp) (by simp) (eb (f a))
  exact cost_le_of_ticks (q.comp p) (Runs.seq hp (Runs.seq move hq))

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  Ticks
  cost
  ticks_cost
  cost_le_of_ticks
  cost_le_bound
  atInput
  cost_congrFun
  cost_comp)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuardsSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- A public record's static description bound. The numerical copy and lane
multiplicities affect only the binary fields in the emitted command. -/
def Record.guardMassBound : Record → ℕ
  | .profile _ _ w hist routes => 12 + 10000*(w+1)*(hist.length+routes.length+1)
  | _ => 1024

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Nodes for the public wiring and profile rows, counting each static row once. -/
def Directory.recordMass (D : Directory) : ℕ :=
  D.records.length + (D.records.map Record.guardMassBound).sum + 1

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetRowsCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Gadget

end Gadget

/-- Total number of digits explicitly named in all binary gadget reports. -/
def Directory.reportWidth (D : Directory) : ℕ := (D.reportedCounts.map List.length).sum

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAExternalBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellSparse CellMacro CellMacro.Generator

/-- Emit literal pushes in the specified chronological order, then enter the body. -/
def pushLiterals : List Bool → Stmt → Stmt
  | [], s => s
  | b :: bs, s => .seq (.fixed (.literal b)) (pushLiterals bs s)

/-- Install an address-ordered external stack before the private-cell body starts. -/
def withExternal (external : List Bool) (body : Stmt) : Stmt := pushLiterals external.reverse body

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFPolynomialDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

/-- Evaluate a fixed nonnegative clock with its own coefficient sum and degree. -/
theorem clock_eval_pow (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1*(n+1)^p.natDegree := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum,one_pow,Nat.mul_one,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (by omega) (p.le_natDegree_of_mem_supp i hi))

/-- An actual run bound at an explicit certified clock degree. -/
theorem cost_pow {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (p : Procedure ea eb f) (a : α) {d : ℕ} (h : p.bound.natDegree ≤ d) :
    p.cost a ≤ p.bound.eval 1*((ea a).length+1)^d :=
  (p.cost_le_bound a).trans ((clock_eval_pow ..).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) h)))

namespace DegreeCertificate

theorem add (p q : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) (k : q.natDegree ≤ j) :
    (p+q).natDegree ≤ max i j := (Polynomial.natDegree_add_le p q).trans (max_le_max h k)

theorem mul (p q : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) (k : q.natDegree ≤ j) :
    (p*q).natDegree ≤ i+j := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h k)

theorem comp (p q : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) (k : q.natDegree ≤ j) :
    (p.comp q).natDegree ≤ i*j := Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul h k)

theorem power (p : Polynomial ℕ) (i j : ℕ) (h : p.natDegree ≤ i) :
    (p^j).natDegree ≤ j*i := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j h)

theorem c (k : ℕ) : (Polynomial.C k).natDegree ≤ 0 := (Polynomial.natDegree_C _).le

theorem x : (Polynomial.X : Polynomial ℕ).natDegree ≤ 1 := Polynomial.natDegree_X.le

theorem numeral (k : ℕ) : (k : Polynomial ℕ).natDegree ≤ 0 := by simp

end DegreeCertificate
end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  clock_eval_pow
  cost_pow)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFMeter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f f' : A → B} {g : B → C}

/-- Input-specific operational cost together with the lengths of the two words
physically handled by the caller. -/
noncomputable def meter (p : Procedure ea eb f) (a : A) :=
  p.cost a + (ea a).length + (eb (f a)).length + 1

/-- The measured clean run fits in the charge for the procedure on that input. -/
theorem cost_le_meter (p : Procedure ea eb f) (a : A) : p.cost a ≤ meter p a := by
  unfold meter; omega

/-- The input and output words, with one separator, fit in the charge. -/
theorem words_le_meter (p : Procedure ea eb f) (a : A) :
    (ea a).length + (eb (f a)).length + 1 ≤ meter p a := by unfold meter; omega

/-- Changing the mathematical presentation of the same output changes no cost. -/
@[simp] theorem meter_congrFun (p : Procedure ea eb f) (h : ∀ a, f a = f' a) (a : A) :
    meter (p.congrFun h) a = meter p a := by
  simp only [meter,cost_congrFun,h]

/-- A sequential call pays the two actual child charges and a linear copy of the
particular intermediate word. -/
theorem meter_comp (q : Procedure eb ec g) (p : Procedure ea eb f) (a : A) :
    meter (q.comp p) a ≤ 6*(meter p a + meter q (f a)) := by
  have h := cost_comp q p a
  simp only [meter,Function.comp_apply]
  omega

/-- The identity program already has a single native step. -/
theorem meter_identity (ea : A → List Bool) (a : A) :
    meter (identity ea) a ≤ 2*((ea a).length+1) := by
  have h := (identity ea).cost_le_bound a
  change _ ≤ (1 : Polynomial ℕ).eval _ at h
  simp only [Polynomial.eval_one] at h
  simp only [meter,id_eq]
  omega

/-- Printing a constant clears the actual input and writes its fixed output. -/
theorem meter_constant (ea : A → List Bool) (eb : B → List Bool) (b : B) (a : A) :
    meter (constant ea eb b) a ≤ 3*((ea a).length+(eb b).length+1) := by
  have h := (constant ea eb b).cost_le_bound a
  change _ ≤ (Polynomial.C 2*Polynomial.X+Polynomial.C ((eb b).length+2)).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  simp only [meter]; omega

/-- Projection parses the first quoted field and clears the trailing field. -/
theorem meter_first (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (first ea eb) x ≤ 10*((prodCode ea eb x).length+1) := by
  have h := (first ea eb).cost_le_bound x
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 7).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length] at h
  simp only [meter,prodCode,pairBits_length]
  omega

/-- Swapping a pair only parses and requotes its component words. -/
theorem meter_swap (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (swap ea eb) x ≤ 20*((prodCode ea eb x).length+1) := by
  have h := (swap ea eb).cost_le_bound x
  change _ ≤ (Polynomial.C 7*Polynomial.X+Polynomial.C 11).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length] at h
  simp only [meter,prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap]
  omega

/-- The second projection is the installed swap followed by the first projection. -/
theorem meter_second (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    meter (second ea eb) x ≤ 300*((prodCode ea eb x).length+1) := by
  unfold second
  rw [meter_congrFun]
  apply (meter_comp _ _ x).trans
  have h := meter_first eb ea x.swap
  have s := meter_swap ea eb x
  simp only [prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap] at h s ⊢
  omega

/-- Concatenating two raw words has linear operational and framing cost. -/
theorem meter_append (x : List Bool × List Bool) :
    meter append x ≤ 16*((prodCode id id x).length+1) := by
  have h := append.cost_le_bound x
  change _ ≤ (Polynomial.C 11*Polynomial.X+Polynomial.C 8).eval _ at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length,id_eq] at h
  simp only [meter,prodCode,pairBits_length,id_eq,List.length_append]
  omega

/-- Viewing the source through a fixed function preserves the original bit-level program. -/
@[simp] theorem meter_precompose {D : Type} (p : Procedure ea eb f) (q : D → A) (a : D) :
    meter (p.precompose q) a = meter p (q a) := by
  have h : (p.precompose q).cost a = p.cost (q a) := by
    exact le_antisymm ((p.precompose q).cost_le_of_ticks (p.ticks_cost (q a)))
      (p.cost_le_of_ticks ((p.precompose q).ticks_cost a))
  simp only [meter,h]

/-- Changing the mathematical result while retaining the exact same encoded word
preserves the actual charge. -/
@[simp] theorem meter_result {u : A → C} (p : Procedure ea eb f)
    (h : ∀ a, eb (f a) = ec (u a)) (a : A) :
    meter (p.result h) a = meter p a := by
  have hk : (p.result h).cost a = p.cost a := by
    apply le_antisymm
    · apply cost_le_of_ticks
      change Runs p.program _ (singletonStore p.output (ec (u a))) _
      rw [← h a]
      exact p.ticks_cost a
    · apply cost_le_of_ticks
      have hp := (p.result h).ticks_cost a
      change Runs p.program _ (singletonStore p.output (ec (u a))) _ at hp
      rwa [← h a] at hp
  simp only [meter,hk,h]

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter
  cost_le_meter
  words_le_meter
  meter_congrFun
  meter_comp
  meter_identity
  meter_constant
  meter_first
  meter_swap
  meter_second
  meter_append
  meter_precompose
  meter_result)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFPairCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
  {f : A → B} {g : A → C}

/-- An actual clean execution bounds the number of bits appearing on its output port. -/
theorem output_length_le_cost (p : Procedure ea eb f) (a : A) :
    (eb (f a)).length ≤ (ea a).length + p.cost a := by
  have h := (p.ticks_cost a).length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases same : p.output = p.input
  · simpa only [same,Function.update_self] using h
  · simp only [Function.update_of_ne same,List.length_nil,Nat.zero_add] at h
    omega

/-- Calling the first component of a pair while the second word is retained in place
charges the original runtime, the decoded input and the returned word. -/
theorem cost_left (p : Procedure ea eb f) (ec : C → List Bool) (x : A × C) :
    (p.left ec).cost x ≤ 14*(prodCode ea ec x).length+8*p.cost x.1+11 := by
  obtain ⟨t,ht,run⟩ := ((p.atInput x.1).left (fun _ : Unit => ec x.2)).runs ((),())
  apply ((p.left ec).cost_le_of_ticks run).trans
  change t ≤ (Polynomial.C 14*Polynomial.X + Polynomial.C 8*Polynomial.C (p.cost x.1)+Polynomial.C 11).eval
    (prodCode ea ec x).length at ht
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using ht

theorem cost_swap (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (swap ea eb).cost x ≤ 7*(prodCode ea eb x).length+11 := by
  apply ((swap ea eb).cost_le_bound x).trans
  change (Polynomial.C 7*Polynomial.X+Polynomial.C 11).eval _ ≤ _
  simp

/-- Acting separately on two words by the native split, swap, and join routines pays an
affine amount in the original word lengths and the two particular executions. -/
theorem cost_parallel {D : Type} {ed : D → List Bool} {h : C → D}
    (p : Procedure ea eb f) (q : Procedure ec ed h) (a : A) (c : C) :
    (p.parallel q).cost (a,c) ≤ 1000*((ea a).length+(ec c).length+p.cost a+q.cost c+1) := by
  unfold parallel
  rw [cost_congrFun]
  have hl := cost_left p ec (a,c)
  have hm := cost_comp (swap eb ec) (p.left ec) (a,c)
  have hr := cost_comp (q.left eb) ((swap eb ec).comp (p.left ec)) (a,c)
  have hs := cost_comp (swap ed eb) ((q.left eb).comp ((swap eb ec).comp (p.left ec))) (a,c)
  have hsl := cost_swap eb ec (f a,c)
  have hsr := cost_swap ed eb (h c,f a)
  have hrl := cost_left q eb (c,f a)
  have ha := output_length_le_cost p a
  have hc := output_length_le_cost q c
  simp only [prodCode,pairBits_length,Function.comp_apply,Prod.swap_prod_mk] at *
  omega

/-- The two real invocations plus the finite pairing wrapper have linear total cost. -/
theorem cost_pair (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (p.pair q).cost a ≤ 10^9*(p.cost a+q.cost a+(ea a).length+1) := by
  unfold pair
  apply (cost_comp _ _ a).trans
  have hp := cost_parallel p q a a
  have hd := (duplicate ea).cost_le_bound a
  change _ ≤ (Polynomial.C 14*Polynomial.X+Polynomial.C 8).eval _ at hd
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at hd
  simp only [prodCode,pairBits_length]
  omega

/-- Identity returns its input immediately. -/
theorem cost_identity (ea : A → List Bool) (a : A) : (identity ea).cost a ≤ 1 := by
  simpa [identity] using (identity ea).cost_le_bound a

/-- Copying out the first component and clearing the second costs linearly many transitions. -/
theorem cost_first (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (first ea eb).cost x ≤ 16*((prodCode ea eb x).length+1) := by
  apply ( (first ea eb).cost_le_bound x).trans
  simp only [first,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- A second-component projection swaps the actual pair and copies its actual swapped encoding. -/
theorem cost_second (ea : A → List Bool) (eb : B → List Bool) (x : A × B) :
    (second ea eb).cost x ≤ 64*((prodCode ea eb x).length+1) := by
  unfold second
  rw [cost_congrFun]
  apply (cost_comp _ _ x).trans
  have hf := cost_first eb ea x.swap
  have hs := (swap ea eb).cost_le_bound x
  simp only [swap,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    prodCode,pairBits_length,Prod.fst_swap,Prod.snd_swap] at *
  omega

/-- A constant word is printed after clearing the actual argument word. -/
theorem cost_constant (ea : A → List Bool) (eb : B → List Bool) (b : B) (a : A) :
    (constant ea eb b).cost a ≤ 16*((ea a).length+(eb b).length+1) := by
  apply ( (constant ea eb b).cost_le_bound a).trans
  simp only [constant,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Concatenating the two encoded words costs linearly many transitions. -/
theorem cost_append (x : List Bool × List Bool) :
    append.cost x ≤ 16*((prodCode id id x).length+1) := by
  apply ( append.cost_le_bound x).trans
  simp only [append,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Reinterpreting the domain of a procedure preserves each individual running time. -/
@[simp] theorem cost_precompose (p : Procedure ea eb f) (h : C → A) (c : C) :
    (p.precompose h).cost c = p.cost (h c) := by
  apply le_antisymm
  · exact cost_le_of_ticks _ (p.ticks_cost (h c))
  · exact cost_le_of_ticks _ ((p.precompose h).ticks_cost c)

/-- Changing only the proof of the input and output encodings has no operational charge. -/
@[simp] theorem cost_congrEncoding (p : Procedure ea eb f) {ea' : A → List Bool} {eb' : B → List Bool}
    (ha : ∀ a, ea a = ea' a) (hb : ∀ b, eb b = eb' b) (a : A) :
    (p.congrEncoding ha hb).cost a = p.cost a := by
  have iff (t : ℕ) : (p.congrEncoding ha hb).Ticks a t ↔ p.Ticks a t := by
    change Runs p.program (singletonStore p.input (ea' a)) (singletonStore p.output (eb' (f a))) t ↔ _
    rw [← ha a,← hb (f a)]
  exact le_antisymm (cost_le_of_ticks _ ((iff _).mpr (p.ticks_cost a)))
    (cost_le_of_ticks _ ((iff _).mp ((p.congrEncoding ha hb).ticks_cost a)))

/-- Reinterpreting a mathematical result with the same exact output word costs nothing. -/
@[simp] theorem cost_result (p : Procedure ea eb f) (h : ∀ a, eb (f a) = ec (g a)) (a : A) :
    (p.result h).cost a = p.cost a := by
  have iff (t : ℕ) : (p.result h).Ticks a t ↔ p.Ticks a t := by
    change Runs p.program _ (singletonStore p.output (ec (g a))) t ↔ _
    rw [← h a]
    rfl
  exact le_antisymm (cost_le_of_ticks _ ((iff _).mpr (p.ticks_cost a)))
    (cost_le_of_ticks _ ((iff _).mp ((p.result h).ticks_cost a)))

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  output_length_le_cost
  cost_left
  cost_parallel
  cost_pair
  cost_identity
  cost_first
  cost_second
  cost_constant
  cost_append
  cost_precompose
  cost_congrEncoding
  cost_result)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFMeterPair
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f : A → B} {g : A → C}

/-- Pairing subroutine results only changes the constant in their summed charge. -/
theorem meter_pair (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (p.pair q).meter a ≤ 2*10^9*(p.meter a + q.meter a) := by
  have h := cost_pair p q a
  simp only [meter,prodCode,pairBits_length]
  omega

/-- The code of a pair fits within twice the two source charges. -/
theorem pair_words_le (p : Procedure ea eb f) (q : Procedure ea ec g) (a : A) :
    (prodCode eb ec (f a,g a)).length+1 ≤ 2*(p.meter a+q.meter a) := by
  simp only [prodCode,pairBits_length,meter]
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter_pair
  pair_words_le)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFIterationCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α : Type} {ea : α → List Bool} {f : α → α}

/-- Reusing a designated argument register incurs two linear word moves in addition to the native call. -/
theorem cost_inplace (p : Procedure ea ea f) (a : α) :
    p.inplace.cost a ≤ p.cost a + 4*(ea a).length + 4*(ea (f a)).length + 4 := by
  have h₁ := moveWord_runs (Sum.inr 0 : p.K ⊕ Fin 2) (Sum.inl p.input) (Sum.inr 1) (by simp) (by simp) (by simp) (ea a)
  have h₂ := (p.ticks_cost a).relabel (leftEmbed p.K (Fin 2)) (fun _ => [])
  simp only [overlay_singleton] at h₂
  have h₃ := moveWord_runs (Sum.inl p.output : p.K ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1) (by simp) (by simp) (by simp) (ea (f a))
  exact (p.inplace.cost_le_of_ticks (Runs.seq h₁ (Runs.seq h₂ h₃))).trans (by omega)

theorem loop_clock {L : Type} [DecidableEq L] (p : Procedure ea ea f)
    (he : p.output=p.input) (k : L) (n : ℕ) (a : α) (C : ℕ)
    (hC : ∀ i<n, p.cost ((f^[i]) a) ≤ C) (s : Store L) (hs : s k=List.replicate n true) :
    ∃ c ≤ n*(C+1)+1, Runs (.loop (Sum.inr k) (p.program.relabel Sum.inl) (p.program.relabel Sum.inl))
        (sumStore (singletonStore p.input (ea a)) s)
        (sumStore (singletonStore p.input (ea ((f^[n]) a))) (Function.update s k [])) c := by
  induction n generalizing a s with
  | zero =>
    have hu : Function.update s k [] = s := by
      change s k = [] at hs
      rw [← hs,Function.update_eq_self]
    rw [Function.iterate_zero_apply,hu]
    exact ⟨1,by simp,Runs.loop_nil hs⟩
  | succ n ih =>
    let t := Function.update s k (List.replicate n true)
    obtain ⟨ct,hct,rest⟩ := ih (f a) (fun i hi => by simpa only [Function.iterate_succ_apply] using hC (i+1) (by omega))
      t (Function.update_self ..)
    have one := p.ticks_cost a
    change Runs p.program _ (singletonStore p.output _) _ at one
    rw [he] at one
    have body := one.left t
    have head : sumStore (singletonStore p.input (ea a)) s (Sum.inr k)=true::List.replicate n true := by
      simpa only [sumStore_right,List.replicate_succ] using hs
    have run := Runs.loop_true head (by simpa only [sumStore_update_right] using body) rest
    refine ⟨ct+p.cost a+1,?_,?_⟩
    · have h := hC 0 (by omega)
      rw [Function.iterate_zero_apply] at h
      rw [Nat.succ_mul]
      omega
    · simpa only [t,Function.update_idem,Function.iterate_succ_apply] using run

theorem move_on_bank {K : Type} [DecidableEq K] (a b z : K) (hab : a≠b) (haz : a≠z) (hbz : b≠z)
    (s : Store K) (hz : s z = []) (hb : s b = []) :
    Runs (moveWord a b z) s (Function.update (Function.update s a []) b (s a)) (4*(s a).length+2) := by
  let t := Function.update (Function.update s a []) z (s a).reverse
  have h₁ : Runs (reverseMove a z) s t (2*(s a).length+1) := by simpa [t,hz] using reverseMove_runs a z haz s
  have h₂ := reverseMove_runs z b hbz.symm t
  have htz : t z = (s a).reverse := Function.update_self ..
  have htb : t b = [] := by simp [t,hbz,Ne.symm hab,hb]
  rw [htz,htb,List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  have he : Function.update t z [] = Function.update s a [] := by
    dsimp [t]
    rw [Function.update_idem]
    apply Function.update_eq_self_iff.mpr
    rw [Function.update_of_ne haz.symm,hz]
  rw [he] at h₂
  have hh := Runs.seq h₁ h₂
  unfold moveWord
  rw [← show 2*(s a).length+1+(2*(s a).length+1) = 4*(s a).length+2 by omega]
  exact hh

/-- Charge the actual body on the orbit visited by the installed iterator. The
size invariant in its type can use any growth polynomial. Only visited lengths
and costs enter the displayed estimate. -/
theorem cost_iterate (p : Procedure ea ea f) (q : Polynomial ℕ)
    (growth : ∀ n a i, i ≤ n → (ea ((f^[i]) a)).length ≤ q.eval (n+(ea a).length))
    (n : ℕ) (a : α) {L C : ℕ} (hL : ∀ i ≤ n, (ea ((f^[i]) a)).length ≤ L)
    (hC : ∀ i < n, p.cost ((f^[i]) a) ≤ C) :
    (p.iterate q growth).cost (n,a) ≤ n*(C+8*L+5)+7*n+4*(ea a).length+9 := by
  let r := p.inplace
  let s : Store (r.K ⊕ Fin 4) := singletonStore (.inr 0) (prodCode unaryCode ea (n,a))
  let u : Store (r.K ⊕ Fin 4) := Function.update (singletonStore (.inr 0) (ea a)) (.inr 1) (List.replicate n true)
  let v := sumStore (singletonStore r.input (ea a)) (singletonStore (1 : Fin 4) (List.replicate n true))
  have parse : Runs (unquoteMove (.inr 0) (.inr 1) (.inr 2) (.inr 3)) s u (7*n+6) := by
    have run := unquoteMove_runs (Sum.inr 0 : r.K ⊕ Fin 4) (.inr 1) (.inr 2) (.inr 3)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (List.replicate n true) (ea a) s
      (by simp [s,singletonStore,prodCode,pairBits,unaryCode]) (by simp [s,singletonStore]) (by simp [s,singletonStore])
    have h₁ : s (.inr 1) = [] := by simp [s,singletonStore]
    rw [h₁,List.append_nil,List.length_replicate] at run
    simpa only [s,u,singletonStore,Function.update_idem] using run
  have move : Runs (moveWord (.inr 0) (.inl r.input) (.inr 2)) u v (4*(ea a).length+2) := by
    have h := move_on_bank (Sum.inr 0 : r.K ⊕ Fin 4) (.inl r.input) (.inr 2) (by simp) (by simp) (by simp)
      u (by simp [u,singletonStore]) (by simp [u,singletonStore])
    have h₀ : u (.inr 0) = ea a := by simp [u,singletonStore]
    rw [h₀] at h
    convert h using 1
    funext j
    cases j with
    | inl k => by_cases hk : k=r.input <;> simp [v,u,singletonStore,Function.update,hk]
    | inr i => fin_cases i <;> simp [v,u,singletonStore,Function.update]
  have hb (i : ℕ) (hi : i < n) : r.cost ((f^[i]) a) ≤ C+8*L+4 := by
    apply (cost_inplace p _).trans
    have h₀ := hL i hi.le
    have h₁ := hL (i+1) hi
    rw [Function.iterate_succ_apply'] at h₁
    have := hC i hi
    omega
  obtain ⟨cl,hcl,loop⟩ := loop_clock r rfl (1 : Fin 4) n a _ hb (singletonStore 1 (List.replicate n true)) (by simp [singletonStore])
  have final : sumStore (singletonStore r.input (ea ((f^[n]) a)))
      (Function.update (singletonStore (1 : Fin 4) (List.replicate n true)) 1 []) =
      singletonStore (Sum.inl r.input) (ea ((f^[n]) a)) := by
    rw [sumStore_singleton_left]
    congr 1
    funext k
    fin_cases k <;> simp [singletonStore,Function.update]
  rw [final] at loop
  apply ((p.iterate q growth).cost_le_of_ticks (a := (n,a)) (Runs.seq parse (Runs.seq move loop))).trans
  rw [show C+8*L+4+1 = C+8*L+5 by omega] at hcl
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_inplace
  cost_iterate)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellEmitSweep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

theorem sweep_eq_sequence (body : FactorBody) (bs : List BoxBlock) (start : ℕ) :
    sweep body bs start = sequence (bs.mapIdx (fun i b => b.fragment
      (start + ((bs.take i).map fun z => z.copies*z.factors.length).sum) body)) := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    rw [sweep, List.mapIdx_cons, ih]
    simp [sequence, Nat.add_assoc]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end


