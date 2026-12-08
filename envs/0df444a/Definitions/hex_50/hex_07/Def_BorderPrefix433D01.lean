-- Prove2me | Definitions.hex_50.hex_07.Def_BorderPrefix433D01
-- name    : BorderPrefix433D01
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:58:18.513622+00:00
-- url     : https://prove2.me/theorems/500796f0-5342-5ba4-8317-cbac8748450b
-- title:
--   Records and tables of a signed transmission
-- statement:
--   These types describe the reference packet, site strings, source records and safe tables for a scheduled transmission. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TransmissionReferencePacket.lean

import Mathlib
import Definitions.hex_67.hex_ad.Def_BorderRealization433D05
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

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
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.VPVNP.RAMRecordIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Look up a slot in the flattened array by its group index and within-group offset. -/
theorem getElem?_flatten_rect {rows : List (List α)} {W : ℕ}
    (hw : ∀ r ∈ rows, r.length = W) {v j : ℕ} (hv : v < rows.length) (hj : j < W) :
    rows.flatten[v * W + j]? = rows[v][j]? := by
  induction rows generalizing v with
  | nil => simp at hv
  | cons r rows ih =>
    have hr : r.length = W := hw r (by simp)
    cases v with
    | zero =>
      simpa only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero] using
        (List.getElem?_append_left (l₁ := r) (l₂ := rows.flatten) (i := j) (hr ▸ hj))
    | succ v =>
      have hv' : v < rows.length := by simpa using hv
      simp only [List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by omega), hr]
      rw [show v * W + W + j - W = v * W + j by omega]
      exact ih (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)) hv'

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Both endpoints compute the same relay from their copy of the ordered
transmission list. -/
theorem relay_swap (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    relay hR h j = relay hR h.symm j := by
  have hp : pool u w = pool w u := by
    ext x
    simp [pool, and_comm]
  simp only [relay, orderEmbOfFin_apply]
  congr 1
  rw [hp]

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeBalancing
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- Independence of two bit indicators with disjoint endpoint sets. -/
theorem expect_hit_mul (p q : Pattern C L) (hd : Disjoint p.sites q.sites) :
    (𝔼 x, hit p x * hit q x) = chance p * chance q := by
  classical
  let r : Pattern C L := ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩
  have eqh (x : C → L) : hit p x * hit q x = hit r x := by
    have hr : (∀ c ∈ r.sites, x c = r.value c) ↔
        (∀ c ∈ p.sites, x c = p.value c) ∧ (∀ c ∈ q.sites, x c = q.value c) := by
      constructor
      · intro h
        exact ⟨fun c hc ↦ by simpa [r,hc] using h c (mem_union_left _ hc),
          fun c hc ↦ by simpa [r,Finset.disjoint_right.mp hd hc] using h c (mem_union_right _ hc)⟩
      · rintro ⟨hp,hq⟩ c hc
        rcases mem_union.mp hc with h | h
        · simpa [r,h] using hp c h
        · simpa [r,Finset.disjoint_right.mp hd h] using hq c h
    simp only [hit, hr]
    split_ifs <;> simp_all
  simp_rw [eqh, expect_hit]
  simp [chance, r, Finset.card_union_of_disjoint hd, pow_add]

variable {E : Type*} [Fintype E]

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeFirstMinimum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {β : Type*} [LinearOrder β] {n : ℕ}

/-- Characterization of the index returned by the public first-minimum scan,
including ties and a singleton search range. -/
theorem firstMinimum_eq_iff (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i ≤ j := by
  have hsome : (List.finRange (n+1)).argmin f ≠ none := by
    intro hn
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp hn] at hm
    contradiction
  have he : firstMinimum f = i ↔ (List.finRange (n+1)).argmin f = some i := by
    unfold firstMinimum
    cases h : (List.finRange (n+1)).argmin f <;> simp_all
  rw [he, List.argmin_eq_some_iff]
  simp only [List.mem_finRange, List.idxOf_finRange, true_implies, true_and]
  rfl

/-- Checking strict improvements before the advertised index and ordinary
minimality afterwards is equivalent to checking the exact first minimizer. -/
theorem firstMinimum_eq_iff_scan (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j < i, f i < f j) ∧ ∀ j, i < j → f i ≤ f j := by
  rw [firstMinimum_eq_iff]
  constructor
  · rintro ⟨h,hfirst⟩
    exact ⟨fun j hj => lt_of_not_ge fun hz => hj.not_ge (hfirst j hz), fun j _ => h j⟩
  · rintro ⟨hleft,hright⟩
    constructor
    · intro j
      rcases lt_trichotomy j i with h|rfl|h
      · exact (hleft j h).le
      · rfl
      · exact hright j h
    · intro j hj
      exact le_of_not_gt fun h => (hleft j h).not_ge hj

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

/-- No intermediate load exceeds the total charge of the groups already assigned. -/
theorem loads_le (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) (j : Fin (r+1)) :
    loads r ws k j ≤ ∑ i ∈ Finset.range k, ws i := by
  induction k generalizing j with
  | zero => simp [loads]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases h : j = owner r ws k
    · subst j
      simpa [loads,owner] using Nat.add_le_add_right (ih (owner r ws k)) (ws k)
    · simpa [loads,owner,show j ≠ firstMinimum (loads r ws k) from h] using
        (ih j).trans (Nat.le_add_right _ _)

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedDigits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

theorem consRank {r n : ℕ} (x : Fin r) (f : Fin n → Fin r) :
    (finFunctionFinEquiv (Fin.cons x f) : ℕ) = x.val + r * (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ, finFunctionFinEquiv_apply, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem insertDigit_step {r : ℕ} (x : Fin r) (place digit tail : ℕ) :
    insertDigit r (r * place) digit (x.val + r * tail) =
      x.val + r * insertDigit r place digit tail := by
  have hx := x.isLt
  have hr : 0 < r := Nat.zero_lt_of_lt hx
  have hm : (x.val + r * tail) % r = x.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hd : (x.val + r * tail) / r = tail := by
    rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add]
  unfold insertDigit
  rw [Nat.mod_mul, hm, hd, ← Nat.div_div_eq_div_mul, hd]
  ring

/-- The ordinary word-arithmetic formula is the exact `finFunctionFinEquiv` code
of the full tuple with its specified coordinate inserted. -/
theorem rank_insertNth {r n : ℕ} (i : Fin (n+1)) (digit : Fin r) (tail : Fin n → Fin r) :
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin r) digit tail) : ℕ) =
      insertDigit r (r^i.val) digit.val (finFunctionFinEquiv tail).val := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [Fin.insertNth_zero', consRank]
    simp [insertDigit, Nat.mod_one]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.insertNth_zero', consRank]
      simp [insertDigit, Nat.mod_one]
    | succ i =>
      rw [← Fin.cons_self_tail tail, Fin.insertNth_succ_cons, consRank, ih, consRank,
        Fin.val_succ, pow_succ', insertDigit_step]

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Inverse ordinal on all teams other than the missing one. -/
def unskip (missing i : ℕ) : ℕ := if i ≤ missing then i else i - 1

/-- Evaluate a relay ordinal without constructing the pool as a list. -/
def skipEnds (u w : Fin R) (i : Fin (R - 2)) : Fin R :=
  ⟨skip (max u w).val (skip (min u w).val i.val), by
    have hi := i.isLt
    unfold skip
    split_ifs <;> omega⟩

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAPassImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open scoped BigOperators

/-- Directory address and the two incident contributions for each bin ordinal. -/
structure PassBins where
  /-- Address of the current total in the shared cache. -/
  addr : ℕ → ℕ
  /-- Contribution to remove from the current total on committing a label. -/
  before : ℕ → ℕ
  /-- Contribution to add after committing the label. -/
  after : ℕ → ℕ

/-- Committing the first bins replaces their old incident contributions by the new ones. -/
def PassBins.image (b : PassBins) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i+1 => Function.update (b.image m i) (b.addr i)
      (b.image m i (b.addr i) - b.before i + b.after i)

/-- A bin pass leaves each address outside the visited prefix intact. -/
theorem PassBins.image_off (b : PassBins) (m : ℕ → ℕ) (i a : ℕ)
    (outside : ∀ j < i, a ≠ b.addr j) : b.image m i a = m a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [PassBins.image, Function.update_of_ne (outside i (Nat.lt_succ_self _))]
    exact ih fun j hj => outside j (Nat.lt_succ_of_lt hj)

/-- On a directory of distinct addresses, every visited cache word has its new total. -/
theorem PassBins.image_at (b : PassBins) (m : ℕ → ℕ) (i j : ℕ) (hj : j < i)
    (distinct : ∀ x < i, ∀ y < i, b.addr x = b.addr y → x = y) :
    b.image m i (b.addr j) = m (b.addr j) - b.before j + b.after j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : j = i
    · subst j
      rw [PassBins.image, Function.update_self, b.image_off m i (b.addr i)]
      intro k hk eq
      have := distinct i (by omega) k (by omega) eq
      omega
    · have ne : b.addr j ≠ b.addr i := fun he => h (distinct j hj i (by omega) he)
      rw [PassBins.image, Function.update_of_ne ne]
      exact ih (by omega) fun x hx y hy => distinct x (by omega) y (by omega)

/-- Sum of cached mean times the trial's new incident contribution on the visited prefix. -/
def PassBins.score (b : PassBins) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, m (b.addr j) * b.after j

/-- One new score term is added by advancing the bin ordinal. -/
theorem PassBins.score_succ (b : PassBins) (m : ℕ → ℕ) (i : ℕ) :
    b.score m (i+1) = b.score m i + m (b.addr i) * b.after i := by
  simp [score, Finset.sum_range_succ]

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataSlabs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open CellSlabs Function
open scoped Classical

namespace DataSlabs

variable {A : Type*} [Fintype A] {cells : ℕ}
variable (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)

/-- The slot interval fits into its owning bank even for an empty supplied word. -/
theorem base_end_le (a : A) : base cell row width a + width a ≤ size cell width (cell a) := by
  simpa [base,size] using end_le_capacity row (fun t => if cell t = cell a then width t else 0) a

/-- The fixed-stride absolute address used by the two-word cell-owner directory. -/
noncomputable def address (origin stride : ℕ) (x : (a : A) × Fin (width a)) : ℕ :=
  origin+(cell x.1).val*stride+base cell row width x.1+x.2.val

end DataSlabs
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The compact table contains precisely the nonempty rows at publicly enumerated
candidate positions. -/
theorem Layout.mem_directory_iff (d : Layout) (pp lp : ℕ → ℕ × ℕ) (r : Row) :
    r ∈ d.directory pp lp ↔ ∃ i < d.candidates, d.row pp lp i = r ∧ 0 < r.width := by
  simp only [directory,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  aesop

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryInverse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- A private source bit is inside the reserved tail, and determines its row and
intra-row offset uniquely, even at a boundary between processors. -/
theorem Layout.recover_privateRow (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ) :
    let row := d.privateRow pp j k
    let off := row.offset+e-(d.literal-d.literal/2)
    e < row.width → off < d.literal/2 ∧
      d.recoverPrivate row.team row.processor off = (privateIndex j k,e) := by
  let start := j*d.description
  let tail := d.literal/2
  let num := start/tail+k
  let sl := slice start d.description tail k
  let off := sl.1-num*tail+e
  let pos := sl.1+e
  have hlow : num*tail ≤ sl.1 := le_max_right ..
  have ho : d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) = off := by dsimp [off]; omega
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨hstart,hend,_,hblock⟩ := inside hd
  change start ≤ pos at hstart
  change pos < start+d.description at hend
  change pos < num*tail+tail at hblock
  have hx : num*tail+off = pos := by dsimp only [off,pos]; omega
  have hdiv : pos/d.description = j := quotient (by omega) hstart hend
  change d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) < tail ∧
    d.recoverPrivate (num/d.processors) (num%d.processors)
      (d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail)) = _
  rw [ho]
  refine ⟨by omega,?_⟩
  simp only [recoverPrivate,Nat.div_add_mod',show num*(d.literal/2)+off = pos from hx,hdiv]
  have hsub : num-j*d.description/(d.literal/2) = k := by dsimp only [num,start,tail]; omega
  rw [hsub]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

/-- A live delivery address lies within the processor field and determines its original
public row and local offset. -/
theorem Layout.recover_liveRow (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (hb : 0 < d.block) :
    let row := d.liveRow lp t p f k
    e < row.width → row.offset+e < d.literal ∧
      d.recoverLive row.team row.processor row.field (row.offset+e) = (d.liveIndex t p f k,e) := by
  let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let sl := slice start d.literal d.block k
  let pos := sl.1+e
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨_,hend,hlo,hhi⟩ := inside hd
  change pos < start+d.literal at hend
  have hleft : start ≤ sl.1 := le_max_left ..
  have hx : start+(sl.1-start+e) = pos := by dsimp only [pos]; omega
  have hdiv : pos/d.block = start/d.block+k := quotient hb hlo hhi
  change sl.1-start+e < d.literal ∧ d.recoverLive t p f (sl.1-start+e) = _
  refine ⟨by omega,?_⟩
  change (d.liveIndex t p f ((start+_)/d.block-start/d.block),
    (start+_)-(slice start d.literal d.block ((start+_)/d.block-start/d.block)).1) = _
  rw [hx,hdiv,Nat.add_sub_cancel_left]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The row actually names the cell in the placement directory, and its receiving slot
plus the bit offset is the placed word base plus the logical lane. -/
theorem Layout.destinationKey_placement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) :
    let x := d.destinationKey pp lp bounds b
    (d.row pp lp b.1).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.row pp lp b.1).slot+b.2.val = (d.keyPlacement pp lp x.1).2+x.2.val :=
  (Classical.choose_spec (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))).2 pp lp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP.UniversalMachine

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- Reading a paired exterior slot at the opposite endpoint uses the same
summation variable. -/
theorem blockOf_swap (u v : Fin (R + 1)) (hne : u ≠ v) :
    blockOf u v hne = blockOf v u hne.symm := by
  rcases lt_or_gt_of_ne hne with h | h <;> simp [blockOf, h, not_lt_of_gt h]

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Fixing one coordinate leaves exactly one free choice at each of the other coordinates. -/
theorem card_fixed_symbol {n d : ℕ} (i : Fin (n+1)) (s : Fin d) :
    (Finset.univ.filter fun u : Label (n+1) d ↦ u i = s).card = d^n := by
  simpa only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ s)

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPackets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- The arithmetic readout for every field of the counter. -/
theorem packetDigits_values (t : Fin (packetTrials n d blocks)) :
    let x := packetDigits n d blocks t
    x.2.val = t.val % blocks ∧
    x.1.2 = decide (t.val / blocks % 2 = 1) ∧
    ∀ j : Fin n, let v := t.val / blocks / 2 / (d*d)^j.val % (d*d)
                 (x.1.1 j).1.val = v / d ∧ (x.1.1 j).2.val = v % d := by
  refine ⟨rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
  change ((_ : Fin 2) == 1) = _
  rw [Bool.eq_iff_iff]
  simp [Fin.ext_iff, Fin.modNat, Fin.divNat]

/-- The executable owned-row scan skips precisely the invalid digits. -/
def packetTrial (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    Option (Packet n d blocks) :=
  if h : packetTrialValid t then some (packetRowEquiv i s ⟨t,h⟩).val else none

/-- An unordered row test on a packet is the same as comparing its increasing
coordinate pair with the row's increasing representative. -/
theorem packet_itemRow_eq_iff {width : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (p : Packet n d blocks) :
    itemRow i (.inl p : Item n d blocks width) = Sym2.mk s.val.1 s.val.2 ↔ p.1.1 i = s := by
  change Sym2.mk _ _ = Sym2.mk _ _ ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h₁,h₂⟩)
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · have h := (p.1.1 i).property
      rw [h₁, h₂] at h
      exact (s.property.not_gt h).elim
  · intro h
    exact Or.inl ⟨congrArg (fun v : Symbols d => v.val.1) h,
      congrArg (fun v : Symbols d => v.val.2) h⟩

/-- The scan returns each physical packet assigned to this row exactly once
and emits no packet from a different row. -/
theorem packetTrial_exactly_once {width : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (p : Packet n d blocks) :
    (∃! t, packetTrial i s t = some p) ↔
      itemRow i (.inl p : Item n d blocks width) = Sym2.mk s.val.1 s.val.2 := by
  rw [packet_itemRow_eq_iff]
  constructor
  · rintro ⟨t,ht,_⟩
    unfold packetTrial at ht
    split at ht
    · exact (Option.some.inj ht) ▸ (packetRowEquiv i s ⟨t,‹_›⟩).property
    · contradiction
  · intro hp
    let u := (packetRowEquiv (blocks := blocks) i s).symm ⟨p,hp⟩
    have hu : packetRowEquiv i s u = ⟨p,hp⟩ := Equiv.apply_symm_apply ..
    refine ⟨u.val, ?_, ?_⟩
    · simp only [packetTrial, dite_eq_left u.property, hu]
    · intro t ht
      unfold packetTrial at ht
      split at ht
      · rename_i hv
        have he : packetRowEquiv i s ⟨t,hv⟩ = packetRowEquiv i s u :=
          hu ▸ Subtype.ext (Option.some.inj ht)
        exact congrArg Subtype.val ((packetRowEquiv i s).injective he)
      · contradiction

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalDeclarationWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase VPVNP.RAMSerialization
open scoped Classical

variable {n d blocks K h : ℕ}

theorem read_write (limit x : ℕ) (hx : x < limit) :
    readCode limit (writeCode limit x hx) = x := by simp [readCode, writeCode]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedSingletons
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks width : ℕ}

/-- Number of source and destination candidates for one orientation of a row. -/
def singlePairTrials (n d : ℕ) : ℕ := d^n * d^n

/-- The counter first splits into independent numeric labels, each then read
in little-endian base `d`. -/
def singleOtherLabels (n d : ℕ) : Fin (singlePairTrials n d) ≃ Label n d × Label n d :=
  finProdFinEquiv.symm.trans (finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm)

def fixedLabel (i : Fin (n+1)) (a : Fin d) :
    Label n d ≃ {x : Label (n+1) d // x i = a} where
  toFun u := ⟨i.insertNth (α := fun _ => Fin d) a u, Fin.insertNth_apply_same (α := fun _ => Fin d) i a u⟩
  invFun x := i.removeNth x.val
  left_inv u := Fin.removeNth_insertNth (α := fun _ => Fin d) i a u
  right_inv x := Subtype.ext ((Fin.insertNth_eq_iff (α := fun _ => Fin d)).mpr ⟨x.property.symm,rfl⟩)

/-- Reconstruct the two whole labels by inserting the specified source and
destination symbols at the grouping coordinate. -/
def singleOrderedPairs (i : Fin (n+1)) (a b : Fin d) : Fin (singlePairTrials n d) ≃
    {x : Label (n+1) d × Label (n+1) d // x.1 i = a ∧ x.2 i = b} :=
  (singleOtherLabels n d).trans (((fixedLabel i a).prodCongr (fixedLabel i b)).trans
    Equiv.subtypeProdEquivProd.symm)

/-- Keep the reconstructed labels if they agree in some coordinate. -/
def singleTrialValid (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) : Prop :=
  ¬∀ j, (singleOrderedPairs i a b t).val.1 j ≠ (singleOrderedPairs i a b t).val.2 j

instance (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    Decidable (singleTrialValid i a b t) :=
  inferInstanceAs (Decidable (¬∀ j, (singleOrderedPairs i a b t).val.1 j ≠
    (singleOrderedPairs i a b t).val.2 j))

/-- The candidates that pass the pair test, each repeated over the available
physical bit offsets in that pair. -/
abbrev SingleScan (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :=
  {t : Fin (singlePairTrials n d) // singleTrialValid i a b t} × Fin (blocks*width)

/-- Exact enumeration of the singleton slots belonging to one orientation
of the row. The bit index is carried unchanged. -/
def singleOrderedEquiv (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    SingleScan blocks width i a b ≃
      {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} where
  toFun u :=
    let p := singleOrderedPairs i a b u.1.val
    ⟨(⟨p.val,u.1.property⟩,u.2),p.property⟩
  invFun z :=
    let p := (⟨z.val.1.val,z.property⟩ : {x : Label (n+1) d × Label (n+1) d //
      x.1 i = a ∧ x.2 i = b})
    (⟨(singleOrderedPairs i a b).symm p, by
      unfold singleTrialValid
      rw [Equiv.apply_symm_apply]
      exact z.val.1.property⟩, z.val.2)
  left_inv u := Prod.ext (Subtype.ext ((singleOrderedPairs i a b).symm_apply_apply u.1.val)) rfl
  right_inv z := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

/-- The executable ordered scan emits the accepted singleton at its given offset. -/
def singleTrial (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (bit : Fin (blocks*width)) : Option (SingleSlot n d blocks width) :=
  if h : singleTrialValid i a b t then some (singleOrderedEquiv blocks width i a b (⟨t,h⟩,bit)).val
  else none

/-- Reading a candidate yields the specified physical bit exactly when both
whole labels and the unchanged bit offset match. -/
theorem singleTrial_some_iff (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (bit : Fin (blocks*width)) (z : SingleSlot n d blocks width) :
    singleTrial i a b t bit = some z ↔ (singleOrderedPairs i a b t).val = z.1.val ∧ bit = z.2 := by
  unfold singleTrial
  split
  · rw [Option.some.injEq]
    change (⟨_,_⟩,bit) = z ↔ _
    rw [Prod.ext_iff, Subtype.ext_iff]
  · rename_i h
    constructor
    · intro he
      contradiction
    · rintro ⟨he,_⟩
      exact (h (by unfold singleTrialValid; rw [he]; exact z.1.property)).elim

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- The upper or lower alphabet symbol at the chosen grouping coordinate. -/
def groupSymbol (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) : Fin d :=
  if high then (p.1.1 i).val.2 else (p.1.1 i).val.1

/-- Reversing a packet flips just the first coordinate's grouping bit. -/
def ownerBit (i : Fin (n+1)) (orientation high : Bool) : Bool :=
  if i = 0 then xor high orientation else high

theorem vertex_iff (p : Packet n d blocks) (v : Vertex (n+1)) (i : Fin (n+1)) (high : Bool) :
    vertexLabel p v i = groupSymbol p i high ↔ finTwoEquiv (v i) = ownerBit i p.1.2 high := by
  have h := (p.1.1 i).property.ne
  by_cases hi : i = 0
  · subst i
    cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v 0) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hor, hv, h, h.symm]
  · cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v i) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hi, hv, h, h.symm]

end Cube.Physical.VertexIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISARegisterFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

theorem atom_keep {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {vs : List (Word w)} {z : TeamRAM.Sign}
    {k : Reg} (keep : c.keeps k = true) (ok : (c.atom pub macros s).advance bs vs = some (t,z)) :
    t k = s k := by
  cases c <;> simp only [Code.keeps, decide_eq_true_eq] at keep <;> simp only [Code.atom] at ok
  case binary op d x y =>
    split at ok
    · simp [TeamRAM.Instr.advance] at ok
    · cases bs <;> cases vs <;> simp [TeamRAM.Instr.advance] at ok
      exact ok.1 ▸ Function.update_of_ne keep ..
  case load d a =>
    cases vs with
    | nil => cases bs <;> simp [TeamRAM.Instr.advance] at ok
    | cons v vs => cases vs <;> cases bs <;> simp [TeamRAM.Instr.advance] at ok
                   exact ok.1 ▸ Function.update_of_ne keep ..
  case store a v =>
    cases vs with
    | nil => cases bs <;> simp [TeamRAM.Instr.advance] at ok
    | cons x xs => cases xs <;> cases bs <;> simp [TeamRAM.Instr.advance] at ok
                   exact congrFun ok.1.symm k
  case call j a l =>
    simp only [TeamRAM.Instr.advance] at ok
    split at ok
    · obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp ok
      exact congrFun (congrArg Prod.fst he).symm k
    · contradiction
  all_goals
    cases bs <;> cases vs <;> simp [TeamRAM.Instr.advance] at ok
  all_goals first | exact congrFun ok.1.symm k | exact ok.1 ▸ Function.update_of_ne keep ..

/-- Every genuine run preserves registers that are never destinations in the assembled code. -/
theorem Runs.keepsReg {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) {k : Reg}
    (keep : c.keeps k = true) : t k = s k := by
  induction run with
  | atom _ _ advance => exact atom_keep keep advance
  | seq _ _ h₁ h₂ =>
    obtain ⟨h₁',h₂'⟩ := Bool.and_eq_true_iff.mp keep
    exact (h₂ h₂').trans (h₁ h₁')
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp keep
    apply ih
    split <;> assumption
  | whileDone => rfl
  | whileStep _ _ _ ih₁ ih₂ => exact (ih₂ keep).trans (ih₁ keep)

end RoutingISA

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

/-- The processor and offset are the quotient and remainder in a nonempty block.
The address stays inside the exterior part of this processor's input. -/
theorem physicalBitAddress_bounds {team teams literal link partner pos processors : ℕ}
    (ht : team < teams) (hp : partner < teams) (hd : partner ≠ team) (hl : 0 < link)
    (hpos : pos < processors*link) :
    let stride := 2*literal + (teams-1)*link
    pos/link < processors ∧ pos/link*stride + literal ≤ physicalBitAddress team teams literal link partner pos ∧
    physicalBitAddress team teams literal link partner pos < pos/link*stride + literal + (teams-1)*link := by
  have hrank : (if partner < team then partner else partner-1) < teams-1 := by split <;> omega
  have hr := Nat.mod_lt pos hl
  have hh := Nat.mul_le_mul_right link (Nat.succ_le_of_lt hrank)
  rw [Nat.succ_mul] at hh
  dsimp only [physicalBitAddress]
  exact ⟨(Nat.div_lt_iff_lt_mul hl).mpr hpos, by omega, by omega⟩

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

theorem readings_update {ι : Type*} [DecidableEq ι] {w : ℕ}
    (s : ι → Word w) (i : ι) (v : Word w) :
    readings (Function.update s i v) = Function.update (readings s) i v.val := by
  funext j
  by_cases h : j = i <;> simp [readings, h]

theorem eval_addressOp {w : ℕ} {op : BinaryOp} (x y : Word w)
    (h : addressOpFits w op x.val y.val) :
    (op.eval x y).val = addressOp op x.val y.val ∧ ¬ ((op = .div ∨ op = .mod) ∧ y = 0) := by
  cases op <;> simp_all [addressOpFits, addressOp, BinaryOp.eval]
  · exact Nat.mod_eq_of_lt h
  · exact Fin.sub_val_of_le h
  · exact Nat.mod_eq_of_lt h
  · exact ⟨Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt), fun he => by simp [he] at h⟩
  · exact ⟨Nat.mod_eq_of_lt ((Nat.mod_lt _ h).trans y.isLt), fun he => by simp [he] at h⟩

/-- The unsigned, read-only straight-line evaluator executes on the physical bank
and true memory with at most one tick per code slot. Its returned word values
are exactly those of the unbounded interpretation. -/
theorem Code.runReadOnly {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧
      readings t = c.evalNat (readings pub) (readings m) (readings s) := by
  induction c generalizing s with
  | nop =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | constant d v =>
    refine ⟨_,_,Runs.localStep m rfl rfl,le_rfl,?_⟩
    rw [readings_update]
    simp only [evalNat, Fin.val_ofNat, Nat.mod_eq_of_lt safe]
  | publicWord d i | copy d i =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,readings_update ..⟩
  | load d a => exact ⟨_,_,Runs.load pub macros d a s m,le_rfl,readings_update ..⟩
  | binary op d x y =>
    obtain ⟨hv,hn⟩ := eval_addressOp (s x) (s y) safe
    refine ⟨_,Function.update s d (op.eval (s x) (s y)),Runs.localStep m (by rfl) (by simp [Code.atom, hn]),le_rfl,?_⟩
    rw [readings_update, hv]
    rfl
  | seq a b iha ihb =>
    obtain ⟨es,t,r,hc,hr⟩ := iha s safe.1
    obtain ⟨fs,u,r',hc',hu⟩ := ihb t (hr ▸ safe.2)
    refine ⟨_,u,r.seq r',?_,?_⟩
    · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hc hc')
    · simpa only [Code.evalNat, ← hr] using hu
  | ifLt x y a b iha ihb =>
    by_cases guard : s x < s y
    · have hg : readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : ¬ readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | ifEq x y a b iha ihb =>
    by_cases guard : s x = s y
    · have hg : readings s x = readings s y := congrArg Fin.val guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : readings s x ≠ readings s y := fun he => guard (Fin.ext he)
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | _ => exact safe.elim

/-- Protected register values survive address evaluation, independently of all
the loaded words and the path of the conditionals. -/
theorem Code.evalNat_protected (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    {lo : ℕ} (hc : c.protects lo = true) (i : Reg) (hi : i.val < lo) :
    c.evalNat pub mem s i = s i := by
  induction c generalizing s with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha s ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.evalNat]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    have hd : lo ≤ d.val := of_decide_eq_true hc
    exact Function.update_of_ne (fun he => by subst i; omega) ..
  | _ => rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

theorem bootMemory_zero {w : ℕ} (pub : Arg → Word w) (initial : Memory w) :
    bootMemory pub initial 0 = initial := by funext a; simp [bootMemory]

theorem bootMemory_succ {w : ℕ} (pub : Arg → Word w) (initial : Memory w) (i : Fin 31) :
    Function.update (bootMemory pub initial i.val) ((pub 0).val + i.val)
      (pub ⟨i.val + 1, by omega⟩) = bootMemory pub initial (i.val+1) := by
  funext a
  by_cases ha : a = (pub 0).val+i.val
  · subst a
    simp [bootMemory, i.isLt]
  · rw [Function.update_of_ne ha]
    unfold bootMemory
    split_ifs with h₁ h₂ <;> first | rfl | omega

theorem bootStep_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (i : Fin 31) (hs : s 60 = pub 0)
    (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros (bootStep i) s m es t
      (Function.update m ((pub 0).val+i.val) (pub ⟨i.val+1, by omega⟩)) ∧
      t 60 = pub 0 ∧ traceCost es = 4 := by
  let r₁ : Bank w := Function.update s 59 (pub ⟨i.val+1, by omega⟩)
  let imm : Word 8 := Fin.ofNat _ i.val
  let v : Word w := Fin.ofNat _ imm.val
  let r₂ : Bank w := Function.update r₁ 63 v
  let r₃ : Bank w := Function.update r₂ 62 (BinaryOp.add.eval (r₂ 60) (r₂ 63))
  have a : Runs pub macros (.publicWord 59 ⟨i.val+1,by omega⟩) s m [tick w] r₁ m :=
    Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 63 imm) r₁ m [tick w] r₂ m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.binary .add 62 60 63) r₂ m [tick w] r₃ m := Runs.localStep m rfl rfl
  have d := Runs.store pub macros 62 59 r₃ m
  have addr : (r₃ 62).val = (pub 0).val + i.val := by
    have hi := i.isLt
    simp only [r₃, Function.update_self, BinaryOp.eval, r₂, Function.update_of_ne (by decide : (60:Reg) ≠ 63),
      r₁, Function.update_of_ne (by decide : (60:Reg) ≠ 59), hs, Fin.val_add,
      v, imm, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^8),
      Nat.mod_eq_of_lt (by omega : i.val < 2^w), Nat.mod_eq_of_lt (by omega : (pub 0).val+i.val < 2^w)]
  have val : r₃ 59 = pub ⟨i.val+1,by omega⟩ := by simp [r₃,r₂,r₁,Function.update]
  have final := a.seq (b.seq (c.seq d))
  rw [addr, val] at final
  refine ⟨_,r₃,final,?_,?_⟩
  · simp [r₃,r₂,r₁,Function.update,hs]
  · rfl

theorem bootRows_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hs : s 60 = pub 0) (fits : (pub 0).val+31 ≤ 2^w)
    (n : ℕ) (hn : n ≤ 31) :
    ∃ es t, Runs pub macros (bootRows n hn) s m es t (bootMemory pub m n) ∧
      t 60 = pub 0 ∧ traceCost es = 1+4*n := by
  induction n with
  | zero =>
    rw [bootMemory_zero]
    exact ⟨_,s,Runs.localStep m rfl rfl,hs,rfl⟩
  | succ j ih =>
    obtain ⟨es,t,r,ht,he⟩ := ih (by omega)
    let i : Fin 31 := ⟨j,by omega⟩
    obtain ⟨fs,z,r',hz,hf⟩ := bootStep_run pub macros t (bootMemory pub m j) i ht fits
    rw [bootMemory_succ pub m i] at r'
    refine ⟨_,z,r.seq r',hz,?_⟩
    change VPVNP.RAMBuckets.cost _ (es++fs) = _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost es + traceCost fs = _
    omega

/-- On true shared memory the fixed initializer writes exactly the declared
31 words, preserves every outside address, and uses 126 logical ticks. -/
theorem bootFrame_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros bootFrame s m es t (bootMemory pub m 31) ∧ traceCost es = 126 := by
  let t := Function.update s 60 (pub 0)
  have first : Runs pub macros (.publicWord 60 0) s m [tick w] t m := Runs.localStep m rfl rfl
  obtain ⟨es,z,next,_,hcost⟩ := bootRows_run pub macros t m (Function.update_self ..) fits 31 le_rfl
  refine ⟨_,z,first.seq next,?_⟩
  change 1 + traceCost es = 126
  omega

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

/-- One returning bit handler preserves all the per-range directory and loop registers. -/
def sameRange (s t : Bank w) : Prop := ∀ i : Reg, i.val ≤ 16 → t i = s i

/-- Chronological trace costs add under sequential composition. -/
theorem cost_append (es fs : List (TeamRAM.Event w)) :
    traceCost (es ++ fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISALoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Any returned history of a loop preserves every invariant preserved by
successful body executions and leaves its actual guard false. -/
theorem Runs.while_invariant {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : Bank w → Memory w → Prop)
    (step : ∀ {s m es t mt}, Inv s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv t mt)
    (same : c = .whileLt cursor bound body) (init : Inv s m) :
    Inv t mt ∧ ¬ t cursor < t bound := by
  induction run with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone guard => cases same; exact ⟨init,guard⟩
  | whileStep guard first loop ih₁ ih₂ =>
    cases same
    exact ih₂ rfl (step init guard first)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- A list of store/increment instructions copies exactly the requested registers into
memory, preserving their values and advancing the cursor once per word. -/
theorem pushWords_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (rs : List Reg)
    (s : Bank w) (m : Memory w) (a : ℕ) (hc : s 20 = word w a) (hu : s 1 = 1)
    (hfit : a + rs.length < 2^w) (hreg : ∀ r ∈ rs, r ≠ 20) :
    ∃ es, Runs pub macros (pushWords rs) s m es
      (Function.update s 20 (word w (a+rs.length))) (putWords m a (rs.map s)) ∧
      traceCost es = 2*rs.length+1 := by
  induction rs generalizing s m a with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.map_nil, putWords, pushWords, ← hc, Function.update_eq_self]
    exact ⟨_, Runs.localStep m rfl rfl, rfl⟩
  | cons r rs ih =>
    simp only [List.length_cons] at hfit
    have ha : (s 20).val = a := hc ▸ word_val w a (by omega)
    let m' := Function.update m a (s r)
    let s' := Function.update s 20 (word w (a+1))
    have store := Runs.store pub macros 20 r s m
    rw [ha] at store
    have add : Runs pub macros (.binary .add 20 20 1) s m' [tick w] s' m' := by
      apply Runs.localStep _ rfl
      simp only [s',Code.atom,BinaryOp.eval,hc,hu,word_add,DiagonalResidueRAM.word_one]
      rfl
    have hs' : s' 1 = 1 := by simpa [s'] using hu
    obtain ⟨es,h,ct⟩ := ih s' m' (a+1) (Function.update_self ..) hs' (by omega)
      (fun v hv => hreg v (List.mem_cons_of_mem _ hv))
    have map_eq : rs.map s' = rs.map s := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (hreg v (List.mem_cons_of_mem _ hv)) ..
    have rend : Function.update s' 20 (word w (a+1+rs.length)) =
        Function.update s 20 (word w (a+(rs.length+1))) := by
      dsimp only [s']; rw [Function.update_idem]; congr 2; omega
    rw [rend, map_eq] at h
    exact ⟨_, .seq store (.seq add h), by
      change 1+(1+traceCost es) = 2*(rs.length+1)+1
      omega⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingCommon
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- First padding position, computed from both oriented loads at the actual table base. -/
def BroadcastFrame.paddingFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (base i : ℕ) : ℕ :=
  f.header + mem (pairIndex base f.teams f.team i) + mem (pairIndex base f.teams i f.team)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectoryModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open Finset RoutingISA

/-- The pair rank is a genuine radix-`d²` digit. -/
theorem pairDigit_lt (d u v i : ℕ) (hd : 0 < d) : pairDigit d u v i < d*d := by
  have hu : digit d u i < d := Nat.mod_lt _ hd
  have hv : digit d v i < d := Nat.mod_lt _ hd
  have hlo : min (digit d u i) (digit d v i) + 1 ≤ d := (min_le_left ..).trans_lt hu
  have hhi : max (digit d u i) (digit d v i) < d := max_lt hu hv
  have h := Nat.mul_le_mul_right d hlo
  rw [Nat.succ_mul] at h
  unfold pairDigit
  omega

/-- The accumulated prefix fits the corresponding radix power. -/
theorem cubeRank_lt (d u v k : ℕ) (hd : 0 < d) : cubeRank d u v k < (d*d)^k := by
  induction k with
  | zero => simp [cubeRank]
  | succ k ih =>
    have h := Nat.mul_le_mul_left ((d*d)^k) (Nat.succ_le_of_lt (pairDigit_lt d u v k hd))
    rw [Nat.mul_succ] at h
    simp only [cubeRank, Finset.sum_range_succ, pow_succ]
    change cubeRank d u v k + _ < _
    rw [Nat.mul_comm (pairDigit d u v k)]
    omega

/-- The accumulated vertex ordinal fits in the binary digit bound. -/
theorem vertexNo_lt (d u v k : ℕ) : vertexNo d u v k < 2^k := by
  induction k with
  | zero => simp [vertexNo]
  | succ k ih =>
    have hb : flip d u v k ≤ 1 := Bool.toNat_le _
    have hp : 2^(k-1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mul_le_mul_right (2^(k-1)) hb
    simp only [Nat.one_mul] at hm
    simp only [vertexNo, Finset.sum_range_succ, pow_succ]
    change vertexNo d u v k + _ < _
    split <;> omega

/-- Register ABI for the outer pair loop. Register 9 is its counter. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.d | 4 => l.axes | 5 => l.Z
  | 6 => l.blocks | 7 => l.table | 8 => l.count | 10 => l.d*l.d | _ => 0

/-- Registers fixed throughout both counted loops. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val ≤ 10 → j.val ≠ 9 → z.reg j = l.param j.val

/-- Runtime capacities for the actual addresses and ordinary numeric intermediates. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  positive : 0 < l.d
  axes : l.axes < 2^w
  radix : l.d*l.d < 2^w
  vertices : 2^l.axes < 2^w
  /-- Includes the unscaled oriented ordinal even if the number of blocks is zero. -/
  packets : 2*l.count*(l.blocks+1) < 2^w
  directory : l.table + 3*l.count < 2^w
  frame : l.frame+91 < 2^w
  header : l.header+7 < 2^w

/-- The radix-square width and the ordered-pair table have identical capacity. -/
theorem Layout.radixPower (l : Layout) : (l.d*l.d)^l.axes = l.count := by rw [mul_pow]; rfl

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- The frame slot values loaded by the scheduler. -/
def TableLayout.frameFields (l : TableLayout) (mem : ℕ → ℕ) : Prop :=
  mem (l.frame+1) = l.teams ∧ mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.count ∧
  mem (l.frame+16) = l.widths ∧ mem (l.frame+17) = l.offsets ∧ mem (l.frame+18) = l.used ∧
  mem (l.frame+20) = l.ordinals

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduledLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A syntactic check that a named register is not written by a read-only fragment. -/
def Code.leaves (j : Reg) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (j ≠ d)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.leaves j && b.leaves j
  | _ => true

/-- The word-level rank obtained by the two conditional decrements. -/
def rankWord (a b v : ℕ) : ℕ :=
  let z := if a < v then v-1 else v
  if b < v then z-1 else z

def rankTail : Code := .block [
  .copy 29 22, .ifLt 26 22 (.binary .sub 29 29 1) .nop,
  .ifLt 27 22 (.binary .sub 29 29 1) .nop, .ifLt 29 18 quotientWord .nop]

def sortedLength : Code := .block [
  orderPair 21 23 26 27, pairAddress 19 26 27 3 8, .load 18 19, rankTail]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAOffsetMemory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The computed triple and pair prefixes, together with frame preservation. -/
structure OffsetMemory (l : TableLayout) (row : ℕ → TableRow) (old mem : ℕ → ℕ)
    (off used : ℕ) : Prop where
  /-- All earlier partner offsets have been written. -/
  front : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams, (u*l.teams+v)*l.teams+j < off →
    mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All earlier oriented leg totals have been written. -/
  total : ∀ u < l.teams, ∀ v < l.teams, u*l.teams+v < used →
    mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- Every address outside the two output arrays retains its original word. -/
  other : ∀ i, ¬ l.contains .offsets i → ¬ l.contains .used i → mem i = old i

variable {l : TableLayout} {row : ℕ → TableRow} {old mem : ℕ → ℕ} {off used w : ℕ}

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Fixed-state evaluation of a public field read through scratch registers 62 and 63. -/
theorem readFrame_fixedEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

/-- A public field read fits whenever its frame address fits. -/
theorem readFrame_fixedSafe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableIntervalImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory update for one complete interval in the record pass. -/
def TableLayout.storeRecord (l : TableLayout) (r : TableRow) (i : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let k := l.widths+l.pairKey r.first r.second
  if r.first = r.second then Function.update mem (l.ordinals+i) 0
  else Function.update (Function.update mem (l.ordinals+i) (mem k)) k (mem k+r.width)

/-- The full width table, completed ordinal prefix, and preserved external contents
after processing exactly the first `i` descriptors. -/
structure TableLayout.IntervalImage (l : TableLayout) (row : ℕ → TableRow)
    (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The square table records every unordered pair's cumulative width. -/
  widths : ∀ k < l.teams^2, mem (l.widths+k) = l.pairWidth row i k
  /-- Every processed interval has the starting ordinal of that interval. -/
  ordinals : ∀ j < i, mem (l.ordinals+j) = l.ordinal row j
  /-- Other arrays and unallocated addresses retain their initial contents. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x → mem x = before x

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterDigits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Ordered nondeterministic input consumed by this one instruction fragment. -/
def Digit.choices : Digit → List Bool
  | .privateBit b => [b] | _ => []

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Full addressed result including preservation outside the written locations. -/
def image (l : Layout) (m : ℕ → ℕ) : Acc :=
  ([.clear,.cable,.delivery,.cableBins,.dataBins] : List Phase).foldl
    (fun a p => p.prefix l a (p.count l)) ⟨m,0,0⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISANodes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Offset of the first word at a one-based node pointer. -/
def nodeAddr (base ptr : ℕ) := base + 4 * (ptr-1)

/-- The actual links and three payload words encode this list in memory. -/
inductive Chain (m : ℕ → ℕ) (base : ℕ) : ℕ → List Incident → Prop where
  | nil : Chain m base 0 []
  | cons {ptr : ℕ} {e : Incident} {es : List Incident}
      (live : 0 < ptr) (dir : m (nodeAddr base ptr+1) = e.dir)
      (other : m (nodeAddr base ptr+2) = e.other)
      (width : m (nodeAddr base ptr+3) = e.width)
      (tail : Chain m base (m (nodeAddr base ptr)) es) : Chain m base ptr (e :: es)

/-- Registers whose contents can be replaced in a row load. -/
def rowScratch (r : Reg) : Bool := [5,6,7,8,24,25].contains r

/-- Preservation for unsigned straight-line computations, including writes to memory. -/
theorem keeps_eval {r : Reg} (c : Code) (pub : Arg → ℕ) (z : NatState) (h : c.keeps r = true) :
    (c.fixedEval pub z).reg r = z.reg r := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact (ihb _ hb).trans (iha _ ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Code.fixedEval]
    split <;> first | exact iha _ ha | exact ihb _ hb
  | constant | copy | binary | publicWord | load =>
    exact Function.update_of_ne (of_decide_eq_true h) ..
  | _ => rfl

/-- Reading one row returns its successor and all four cable inputs; the opposite
label is fetched at its public cell index. The row itself is read-only. -/
theorem readNode_eval (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 20 = 1) (four : z.reg 30 = 4) :
    let a := nodeAddr (z.reg 29) (z.reg 24)
    let out := readNode.fixedEval pub z
    out.reg 24 = z.mem a ∧ out.reg 5 = z.mem (a+1) ∧ out.reg 6 = z.mem (a+2) ∧
      out.reg 8 = z.mem (a+3) ∧ out.reg 7 = z.mem (z.reg 21 + z.mem (a+2)) ∧
      out.mem = z.mem ∧ ∀ r, rowScratch r = false → out.reg r = z.reg r := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,rfl,?_⟩
  case refine_6 =>
    intro r hr
    exact keeps_eval _ _ _ ((show ∀ i, rowScratch i = false → readNode.keeps i = true by decide) r hr)
  all_goals try simp [readNode, Code.block, Code.fixedEval, Code.evalNat, addressOp, one, four,
    Function.update, nodeAddr, Nat.add_assoc]

/-- The link address, payload and label address suffice to prevent every overflow
and underflow in a physical row load. -/
theorem readNode_safe (w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 20 = 1) (four : z.reg 30 = 4) (live : 0 < z.reg 24)
    (row : nodeAddr (z.reg 29) (z.reg 24) + 3 < 2^w)
    (label : z.reg 21 + z.mem (nodeAddr (z.reg 29) (z.reg 24) + 2) < 2^w) :
    readNode.fixedSafe w pub z := by
  simp [readNode, Code.block, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
    Code.evalNat, addressOp, addressOpFits, one, four, Function.update, Nat.add_assoc]
  simp only [nodeAddr,Nat.add_assoc] at row label
  omega

end RoutingISA.LabelTrial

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

/-- Preservation of the twelve persistent registers preserves the invariant. -/
theorem Ready.congr {w : ℕ} {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (agree : ∀ i : Reg, i.val < 12 → readings t i = readings s i) : Ready L x t :=
  ⟨(agree 0 (by decide)).trans h.team, (agree 1 (by decide)).trans h.one,
   (agree 2 (by decide)).trans h.zero, (agree 3 (by decide)).trans h.literal,
   (agree 4 (by decide)).trans h.stride, (agree 5 (by decide)).trans h.offset,
   (agree 6 (by decide)).trans h.cursor, (agree 7 (by decide)).trans h.count,
   (agree 8 (by decide)).trans h.width, (agree 9 (by decide)).trans h.ibase,
   (agree 10 (by decide)).trans h.hbase, (agree 11 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsEffects
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Deterministic native fragments have empty choice strings. -/
theorem noChoices {c s m es t mt} (r : Runs pub macros c s m es t mt)
    (h : c.deterministic = true) : es.flatMap TeamRAM.Event.choices = [] := by
  induction r with
  | atom _ _ hs => simp [OAI.Computability.BorderVNP.RoutingISA.deterministic_atom_bits h hs]
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [a ha, b hb]
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [tick, ih (by split <;> assumption)]
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ a b => simp [tick, a h, b h]

/-- The real branch writes the physical input word to the live-column array and makes
exactly one private guess, recording it in register 15. -/
theorem realTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) :
    ∃ es t, Runs pub macros realTail s m es t (Function.update m (s 10+s 6).val (s 14)) ∧
      traceCost es = 4 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ SamePrefix s t ∧
      t 15 = (if b then s 1 else s 2) := by
  let z := effect b s m realTail
  have rr := effect_runs pub macros b s m realTail (by decide)
  refine ⟨z.trace, z.bank, ?_, ?_, ?_, ?_, ?_⟩
  · cases b <;> simpa [z, realTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · cases b <;> rfl
  · cases b <;> rfl
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    have h15 : i ≠ 15 := by intro e; subst i; omega
    cases b <;> simp [z, realTail, Code.block, effect, h16, h15]
  · cases b <;> simp [z, realTail, Code.block, effect, Function.update]

/-- The common suffix changes exactly the designated scratch entry and the cursor in the
persistent register prefix. The increment is the native word addition. -/
theorem stepTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    ∃ es t, Runs pub macros stepTail s m es t (Function.update m (s 9+s 6).val (s 15)) ∧
      traceCost es = 3 ∧ es.flatMap TeamRAM.Event.choices = [] ∧
      SamePrefix (Function.update s 6 (s 6+s 1)) t := by
  let z := effect false s m stepTail
  have rr := effect_runs pub macros false s m stepTail (by decide)
  refine ⟨z.trace, z.bank, ?_, rfl, rfl, ?_⟩
  · simpa [z, stepTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    by_cases he : i = 6 <;> simp [z, stepTail, Code.block, effect, BinaryOp.eval, he, h16]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Header length followed by the forward and reverse leg lengths at this partner. -/
def paddingOffset (mem : ℕ → ℕ) (s : Reg → ℕ) : ℕ :=
  s 6 + mem (pairIndex (s 19) (s 3) (s 2) (s 11)) +
    mem (pairIndex (s 19) (s 3) (s 11) (s 2))

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Register values kept throughout the two counted loops. -/
structure Layout.Ready (l : Layout) (z : NatState) : Prop where
  zeroReg : z.reg 0 = 0
  oneReg : z.reg 1 = 1
  teamCount : z.reg 3 = l.r+1
  groupCount : z.reg 4 = l.groups
  weightBase : z.reg 5 = l.weights
  totalBase : z.reg 6 = l.totals
  ownerBase : z.reg 7 = l.owners

/-- Equalities on the fixed low registers preserve the public layout. -/
theorem Layout.Ready.congr {l : Layout} {a b : NatState} (h : l.Ready a)
    (he : ∀ j : Reg, j.val < 8 → b.reg j = a.reg j) : l.Ready b :=
  ⟨(he 0 (by decide)).trans h.zeroReg,(he 1 (by decide)).trans h.oneReg,
    (he 3 (by decide)).trans h.teamCount,(he 4 (by decide)).trans h.groupCount,
    (he 5 (by decide)).trans h.weightBase,(he 6 (by decide)).trans h.totalBase,
    (he 7 (by decide)).trans h.ownerBase⟩

/-- Actual word bounds and separation of the input and output intervals. -/
structure Layout.Allocated (l : Layout) (w : ℕ) : Prop where
  weightsFit : ∀ i < l.groups, l.weights+i < 2^w
  totalsFit : ∀ j : Fin (l.r+1), l.totals+j.val < 2^w
  ownersFit : ∀ i < l.groups, l.owners+i < 2^w
  weightsTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.weights+i ≠ l.totals+j.val
  weightsOwners : ∀ i < l.groups, ∀ k < l.groups, l.weights+i ≠ l.owners+k
  ownersTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.owners+i ≠ l.totals+j.val

/-- Memory outside the two writable intervals retains every original word. -/
def Layout.Preserves (l : Layout) (orig mem : ℕ → ℕ) : Prop :=
  ∀ a, (∀ j : Fin (l.r+1), a ≠ l.totals+j.val) → (∀ i < l.groups, a ≠ l.owners+i) →
    mem a = orig a

/-- Prefix semantics of the native group pass. -/
structure Tables (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : Prop where
  totals : ∀ j : Fin (l.r+1), mem (l.totals+j.val) = loads l.r ws k j
  owners : ∀ i < k, mem (l.owners+i) = (owner l.r ws i).val
  other : l.Preserves orig mem

/-- Two writes of the native commit step, to the owner cell and then the total. -/
def commitWords (l : Layout) (ws : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let j := owner l.r ws k
  Function.update (Function.update mem (l.owners+k) j.val)
    (l.totals+j.val) (loads l.r ws k j + ws k)

/-- The native two-store commit realizes the next prefix of the greedy assignment. -/
theorem Tables.commit {l : Layout} {ws orig mem : ℕ → ℕ} {w k : ℕ}
    (t : Tables l ws orig k mem) (al : l.Allocated w) (hk : k < l.groups) :
    Tables l ws orig (k+1) (commitWords l ws k mem) := by
  let j := owner l.r ws k
  constructor
  · intro i
    by_cases h : i = j
    · subst i
      simp [commitWords, loads, owner, j]
    · have ht : l.totals+i.val ≠ l.totals+j.val := by
        intro he
        exact h (Fin.ext (Nat.add_left_cancel he))
      have hw := (al.ownersTotals k hk i).symm
      change Function.update (Function.update mem (l.owners+k) j.val)
        (l.totals+j.val) (loads l.r ws k j + ws k) (l.totals+i.val) =
        Function.update (loads l.r ws k) j (loads l.r ws k j + ws k) i
      rw [Function.update_of_ne ht, Function.update_of_ne hw, Function.update_of_ne h]
      exact t.totals i
  · intro i hi
    have ht := al.ownersTotals i (by omega) j
    rw [commitWords,Function.update_of_ne ht]
    by_cases he : i = k
    · subst i
      simp
    · rw [Function.update_of_ne (show l.owners+i ≠ l.owners+k by omega)]
      exact t.owners i (by omega)
  · intro a ht ho
    rw [commitWords,Function.update_of_ne (ht j),Function.update_of_ne (ho k hk)]
    exact t.other a ht ho

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

/-- Register effect of one actual directory pop. -/
def afterPop (m : Memory w) (s : Bank w) (d c : Reg) : Bank w :=
  Function.update (Function.update s d (m (s c).val)) c (s c + s 1)

end RoutingISA.Transmission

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

/-- An exterior read at the skipped partner rank gives the word for precisely
the wire shared by both endpoints of that physical link. -/
theorem exteriorRows_word (w : ℕ) (u v : Fin (R + 1)) (hd : u ≠ v) (j : Fin r)
    (b : Fin link) (links : Wire R r link Edge → Bool) :
    TeamTapeInputEmit.headerWord w ((exteriorRows u j links)[(partnerRank u v hd).val]?.getD []) b =
      TeamTapeInputEmit.word w (links (.inr (blockOf u v hd, j, b))).toNat := by
  have hr : (partnerRank u v hd).val < (exteriorRows u j links).length :=
    by rw [exteriorRows_count]; exact (partnerRank u v hd).isLt
  rw [List.getElem?_eq_getElem hr]
  simp only [exteriorRows, Option.getD_some, List.getElem_ofFn, Fin.eta, TeamTapeInputEmit.headerWord]
  simp [b.isLt, succAbove_partnerRank u v hd]

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsPack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- The decoder has linear cost in the number of input bits and output words. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 8*count*(width+1)+8 := by
  unfold ticks widthTicks
  split <;> nlinarith

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableClear
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Overwrite the first `n` words of the given interval with zero. -/
def zeroPrefix (base n : ℕ) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  if base ≤ a ∧ a < base+n then 0 else mem a

/-- One native zero store extends the cleared prefix by precisely one word. -/
theorem extend_zeroPrefix (base n : ℕ) (mem : ℕ → ℕ) :
    Function.update (zeroPrefix base n mem) (base+n) 0 = zeroPrefix base (n+1) mem := by
  funext a
  by_cases h : a = base+n
  · simp [h,zeroPrefix]
  · rw [Function.update_of_ne h]
    have he : (base ≤ a ∧ a < base+n) ↔ (base ≤ a ∧ a < base+(n+1)) := by omega
    simp only [zeroPrefix, he]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALengthImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Physical

variable {n d : ℕ}

/-- Ordinary word offset of the entry in the square symbol-pair table. -/
theorem entryOrder_val (s t : Fin d) (j : Fin (n+1)) :
    (entryOrder d (n+1) ((s,t),j)).val = (s.val*d+t.val)*(n+1)+j.val := by
  change j.val+(n+1)*(t.val+d*s.val) = _
  ac_rfl

/-- Image of an unordered-pair row array, including its zero padding. -/
def StoredRows (mem : ℕ → ℕ) (base : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) : Prop :=
  ∀ (s t : Fin d) (j : Fin (n+1)), mem (base + (entryOrder d (n+1) ((s,t),j)).val) =
    if s ≤ t then rows (Sym2.mk s t) j else 0

variable {blocks K h : ℕ}

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Register contents on arrival at row `i`, including the two independent directory cursors. -/
structure AtRow (teamId base count ord : Word w) (i : ℕ) (s : Bank w) : Prop where
  /-- The executing team. -/
  team : s 0 = teamId
  /-- Unit increment word. -/
  one : s 1 = 1
  /-- Word used for zero tag and offset. -/
  zero : s 2 = 0
  /-- Address of the next seven-word descriptor. -/
  baseAddr : s 3 = cursorAt base 7 i
  /-- Total number of rows loaded at startup. -/
  bound : s 4 = count
  /-- Number of completed descriptors. -/
  index : (s 5).val = i
  /-- Address of the next ordinal word. -/
  ordinal : s 6 = cursorAt ord 1 i

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInverseBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Whether a fragment has neither stores nor private burst writes. -/
def Code.storeFree : Code → Bool
  | .store .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.storeFree && b.storeFree
  | .whileLt _ _ a => a.storeFree
  | _ => true

/-- A store-free returning fragment leaves the entire actual memory unchanged. -/
theorem Runs.memory_eq_of_storeFree {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es t mt} (r : Runs pub macros c s m es t mt) (h : c.storeFree = true) : mt = m := by
  induction r with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom, Code.storeFree] at atomic h <;> try contradiction
    case binary op d i j =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih jh =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact (jh hr).trans (ih hl)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact ih (by split <;> assumption)
  | whileDone => rfl
  | whileStep _ _ _ ih jh => exact (jh h).trans (ih h)

namespace Transmission

variable {w : ℕ}

/-- Choices of one bit interval, empty at every transmitting or receiving endpoint. -/
def Role.bits (mode : Role) (b : Bool) : List Bool := if mode = .sharedHere then [b] else []

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISARelayProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

def relayReg (s : Reg → ℕ) (u v y q : ℕ) : Reg → ℕ :=
  Function.update (Function.update (Function.update (Function.update s 32 u) 33 v) 34 y) 35 q

/-- The copy-check loop leaves its source table, low registers other than the
quotient and two loaded words, and the entire physical memory intact. -/
structure RelayScanState (bank : Reg → ℕ) (mem : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  /-- The two sides have been compared through every quotient smaller than the cursor. -/
  cursor : z.reg 16 = q
  /-- The shared memory has not been modified. -/
  memory : z.mem = mem
  /-- Registers used by the enclosing pair-table enumeration are preserved. -/
  keep (i : Reg) : i.val < 30 → i ≠ 14 → i ≠ 16 → i ≠ 17 → z.reg i = bank i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAOffsetControl
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Compute the pair address, write the terminal prefix, and advance the relay cursor. -/
def legTail : Code := .block [pairAddress 25 21 22 3 10, .store 25 20, .binary .add 22 22 1]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISARelayLoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- Occupied physical leg words of every unordered pair agree at this relay. -/
def RelayChecks (R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y, RelayWordAgrees pub mem u v y q

def pairCheck : Code := .block [scheduledLengthWord,compareRelayPositions,.binary .add 23 23 1]
def rowCheck : Code := .block [.binary .add 23 21 1,.whileLt 23 3 pairCheck,.binary .add 21 21 1]

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    {l : TableLayout} (al : l.Allocated w) {mem : ℕ → ℕ} {v : ℕ} {len : ℕ → ℕ → ℕ}
    (lengths : RelayLengthRuns pub macros l mem v len) (room : RelayRooms w l.teams len (readings pub) mem v)

include al lengths room

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAOffsetPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

def partnerTail : Code := .block [
  .binary .add 29 20 28, .ifLt 29 20 .reject .nop, .copy 20 29, .binary .add 23 23 1]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingPartner
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The literal non-self branch of the partner loop in `checkPadding`. -/
def paddingPartner : Code := .block (paddingStartSteps ++ [zeroScan])

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedTraceScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM DiagonalResidueRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The chronological concatenation of private bits from the selected row
candidates, as a list indexed by the finite local counter. -/
def rowChoices {N : ℕ} (select : Fin N → Prop) [DecidablePred select] (bs : Fin N → List Bool) :=
  (List.ofFn fun t => if select t then bs t else []).flatten

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

/-- Primary-frame words read before any secondary store. -/
structure Inputs.Loaded (l : Inputs) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Secondary header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Alphabet size. -/
  d : frameField pub mem 59 = l.d
  /-- Direction count. -/
  a : frameField pub mem 60 = l.a
  /-- Packet block count. -/
  blocks : frameField pub mem 109 = l.blocks
  /-- Geometry profile length. -/
  profile : frameField pub mem 110 = l.profile
  /-- Declaration cap. -/
  cap : frameField pub mem 111 = l.cap

/-- Static contents of the secondary header. Field five is the initial coordinate. -/
def Inputs.value (l : Inputs) (n bits : ℕ) : ℕ → ℕ
  | 0 => l.header+13
  | 1 => l.header+13+l.entries
  | 2 => l.entries
  | 3 => l.header+13+2*l.entries
  | 4 => l.a
  | 5 => 0
  | 6 => l.volume n bits
  | 7 => l.blocks
  | 8 => l.packetBase
  | 9 => l.profile
  | 10 => Nat.clog 2 l.a
  | 11 => Nat.clog 2 (l.cap+1)
  | 12 => l.cap
  | _ => 0

/-- Static installation replaces exactly the thirteen secondary words. -/
def Inputs.image (l : Inputs) (n bits : ℕ) (old : ℕ → ℕ) (addr : ℕ) : ℕ :=
  if l.header ≤ addr ∧ addr < l.header+13 then l.value n bits (addr-l.header) else old addr

/-- Word bounds for the concrete installation instructions, including intermediate products. -/
structure Inputs.Fits (l : Inputs) (w n bits frame : ℕ) : Prop where
  /-- Last primary-frame read. -/
  primary : frame+111 < 2^w
  /-- First packet-bank address, stored as a word. -/
  bank : l.packetBase < 2^w
  /-- Symbol-pair square used to compute the unordered-pair count. -/
  square : l.d*l.d < 2^w
  /-- All partial oriented packet counts fit, including the zero-digit prefix. -/
  packets : 2*l.blocks*max 1 ((l.d.choose 2)^n) < 2^w
  /-- Complete row length in selector bits. -/
  volume : l.volume n bits < 2^w
  /-- Exclusive bound for the row decoder. -/
  cap : l.cap+1 < 2^w

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word)

/-- No hidden padding or record separator intervenes between the seven-word rows. -/
theorem encodeRows_length (w : ℕ) (rows : List Row) :
    (encodeRows w rows).length = 7*rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change ((r.words.map (word w)) ++ encodeRows w rs).length = 7*(rs.length+1)
    rw [List.length_append,List.length_map,ih]
    change 7+7*rs.length = _
    omega

/-- The populated count and every occupied output address can be read by the next stage. -/
theorem publish_read {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) :
    publish m frame base rows (frame+9) = word w rows.length ∧
      ∀ i : Fin (encodeRows w rows).length, publish m frame base rows (base+i) = (encodeRows w rows)[i] := by
  refine ⟨Function.update_self ..,fun i => ?_⟩
  rw [publish,Function.update_of_ne (by omega : base+i.val ≠ frame+9)]
  exact putWords_read ..

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACellBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

/-- The actual values and pointers read from the previously constructed memory. -/
def Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop :=
  mem (l.frame+11)=l.cells ∧ mem (l.frame+74)=l.groups ∧ mem (l.frame+48)=l.labels ∧
  mem (l.frame+77)=l.owners ∧ mem (l.frame+72)=l.dest ∧ mem (l.frame+62)=l.powers ∧
  mem (l.frame+63)=l.header ∧ mem (l.frame+92)=l.controls ∧ mem (l.header+5)=l.axis ∧
  mem (l.powers+l.axis)=l.place ∧ mem (l.controls+9)=l.bankStart ∧ mem (l.controls+10)=l.stride

/-- Numeric bounds ensure every addressed word and every intermediate product fits. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  /-- Nonempty group alphabet. -/
  positive : 0 < l.groups
  /-- Nonzero place value. -/
  divisor : 0 < l.place
  /-- All fixed frame offsets and immediate constants fit. -/
  frameRoom : l.frame+93 < 2^w
  /-- The declared coordinate word is accessible. -/
  headerRoom : l.header+5 < 2^w
  /-- Its precomputed positional divisor is accessible. -/
  powerRoom : l.powers+l.axis < 2^w
  /-- Both bank controls are accessible. -/
  controlRoom : l.controls+10 < 2^w
  /-- All labels are accessible. -/
  labelRoom : l.labels+l.cells ≤ 2^w
  /-- All group owners are accessible. -/
  ownerRoom : l.owners+l.groups ≤ 2^w
  /-- The table has two words per cell and its end counter fits. -/
  tableRoom : l.dest+2*l.cells < 2^w
  /-- The entire physical cell-bank allocation fits. -/
  bankRoom : l.bankStart+l.cells*l.stride < 2^w
  /-- Writes cannot affect labels still to be processed. -/
  labelsOff : l.labels+l.cells ≤ l.dest ∨ l.dest+2*l.cells ≤ l.labels
  /-- Writes cannot affect the owner lookups. -/
  ownersOff : l.owners+l.groups ≤ l.dest ∨ l.dest+2*l.cells ≤ l.owners

/-- Both physical words of every processed cell have the prescribed values. -/
theorem Layout.written_at (l : Layout) (orig : ℕ → ℕ) {i c : ℕ} (h : c < i) :
    l.written orig i (l.dest+2*c) = l.owner orig c ∧
      l.written orig i (l.dest+2*c+1) = l.bank c := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : c=i
    · subst c
      simp only [written, Function.update_self, Function.update_of_ne (by omega : l.dest+2*i ≠ l.dest+2*i+1)]
      exact ⟨trivial,trivial⟩
    · have hi : c < i := by omega
      simpa only [written, Function.update_of_ne (by omega : l.dest+2*c ≠ l.dest+2*i+1),
        Function.update_of_ne (by omega : l.dest+2*c ≠ l.dest+2*i),
        Function.update_of_ne (by omega : l.dest+2*c+1 ≠ l.dest+2*i+1),
        Function.update_of_ne (by omega : l.dest+2*c+1 ≠ l.dest+2*i)] using ih hi

/-- Registers retained throughout the counted scan. -/
def Layout.Ready (l : Layout) (z : NatState) (i : ℕ) : Prop :=
  z.reg 0=0 ∧ z.reg 1=1 ∧ z.reg 2=2 ∧ z.reg 3=l.cells ∧ z.reg 4=l.groups ∧
  z.reg 5=l.labels ∧ z.reg 6=l.owners ∧ z.reg 7=l.dest ∧ z.reg 8=l.bankStart ∧
  z.reg 9=l.stride ∧ z.reg 10=l.place ∧ z.reg 11=i

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputParser
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n a : ℕ} {Edge : Type}

/-- Enumerating the pinned literal tail restores the exact length fields and free bits. -/
theorem ofFn_cutTail (n size inner : ℕ) (free : Fin a → Bool) :
    List.ofFn (cutTail n size inner free) =
      TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
        ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, TeamTapeInput.length_parameters, List.length_ofFn]; rfl
  · intros; simp [cutTail]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSafeTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Words read to locate scheduled physical endpoint bits in a team of `R` peers. -/
def scheduleRead (pub : Arg → ℕ) (m : ℕ → ℕ) (R a : ℕ) : Prop :=
  (∃ i ≤ 25, a = pub 0+i) ∨
    (∃ u v j : Fin R, a = tripleIndex (frameField pub m 17) R u v j) ∨
    ∃ u v : Fin R, a = pairIndex (frameField pub m 18) R u v

/-- Equality of all addressed immutable words required by a physical routing lookup. -/
def KeepsSchedule (pub : Arg → ℕ) (R : ℕ) (m m' : ℕ → ℕ) : Prop :=
  ∀ a, scheduleRead pub m R a → m' a = m a

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSafe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The finite directory range occupies consecutive in-range ordinals in the appropriate
unordered demand list. -/
structure ScheduledRange (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (r : Range w) : Prop where
  /-- First team is within the physical cluster. -/
  first : r.teamA.val < f.teams
  /-- Second team is within the physical cluster. -/
  second : r.teamB.val < f.teams
  /-- Nonlocal ordinals fit in the endpoint pair's whole demand list. -/
  demand : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤
    Routing.demand width ⟨r.teamA.val, first⟩ ⟨r.teamB.val, second⟩
  /-- Forming an ordinal for any transmitted bit fits in its native word. -/
  word : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤ 2^w

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionScheduled
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

theorem addFieldVal {w : ℕ} (base : Word w) (k : ℕ) (h : base.val+k < 2^w) :
    (base + Fin.ofNat _ k).val = base.val+k := by
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^w), Nat.mod_eq_of_lt h]

theorem cursorVal {w : ℕ} (base stride i : ℕ) (h : base + i*stride < 2^w) :
    (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i).val = base + i*stride := by
  induction i with
  | zero =>
    simp only [cursorAt, zero_nsmul, add_zero, Nat.zero_mul] at h ⊢
    exact Nat.mod_eq_of_lt (by omega)
  | succ i ih =>
    rw [Nat.succ_mul] at h ⊢
    have prior := ih (by omega)
    rw [cursorAt, succ_nsmul, ← add_assoc]
    change (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i + Fin.ofNat _ stride).val = _
    rw [addFieldVal _ _ (by omega), prior, Nat.add_assoc]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Place value of the grouping coordinate in the little-endian label code. -/
def Layout.place (l : Layout) := l.groups^l.axis

/-- Raw charge for one symbol, obtained by inclusion and exclusion of the two ends. -/
def Layout.raw (l : Layout) :=
  l.blocks*l.blockWidth*(l.alphabet/l.groups)*(2*l.alphabet-l.alphabet/l.groups)

/-- Row location of an unordered symbol pair in the declared square matrix. -/
def Layout.rowAddr (l : Layout) (s t : ℕ) :=
  l.rows + ((min s t)*l.groups + max s t)*l.axes + l.axis

/-- Numeric grouping symbol of a packed cell. -/
def Layout.symbol (l : Layout) (orig : ℕ → ℕ) (c : ℕ) :=
  orig (l.labels+c) / l.place % l.groups

/-- Contribution to group `s` from one ordered pair of symbols.
The two orders count incidence separately at the two ends. -/
def Layout.rowCharge (l : Layout) (orig : ℕ → ℕ) (q s : ℕ) :=
  if q/l.groups = s ∧ s ≠ q%l.groups then orig (l.rowAddr s (q%l.groups)) + l.selectors else 0

/-- Incoming bits at a cell are charged once to its receiving group. -/
def Layout.dataCharge (l : Layout) (orig : ℕ → ℕ) (c s : ℕ) :=
  if l.symbol orig c = s then orig (l.demands+c) else 0

/-- Shared width incident to a symbol after the first `k` ordered-pair reads. -/
def Layout.sharedTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ q ∈ Finset.range k, l.rowCharge orig q s

/-- Delivery width after the first `k` packed-cell reads. -/
def Layout.dataTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ c ∈ Finset.range k, l.dataCharge orig c s

/-- Exact value to store at group `s`. -/
def Layout.weight (l : Layout) (orig : ℕ → ℕ) (s : ℕ) :=
  TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig l.cells s) l.raw

/-- Exact weight after a prefix of a pass. -/
def Phase.value (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i s : ℕ) := match p with
  | .init => if s < i then l.raw else orig (l.weights+s)
  | .shared => TeamNative.scaledWeight (l.sharedTotal orig i s) 0 l.raw
  | .data => TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig i s) l.raw

/-- Exact prefix contents of every output word, with all other addresses preserved. -/
structure Image (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- Output words, including unprocessed slots in the initialization pass. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = p.value l orig i s
  /-- The program only writes the group-weight interval. -/
  outside : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → mem a = orig a

/-- Expected stable values loaded by the physical setup. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1000000 | 3 => l.groups | 4 => l.axes
  | 5 => l.axis | 6 => l.rows | 7 => l.selectors | 8 => l.weights
  | 9 => l.cells | 10 => l.labels | 11 => l.demands | 12 => l.place
  | 13 => l.raw | 14 => l.groups*l.groups | _ => 0

/-- Stable register prefix for the three scans. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val < 15 → z.reg j = l.param j.val

/-- All addresses actually touched during the public scans fit their word and the
input cells stay disjoint from the output interval. -/
structure Layout.Fits (l : Layout) (w : ℕ) (orig : ℕ → ℕ) : Prop where
  positive : 0 < l.groups
  square : l.groups*l.groups < 2^w
  weights : ∀ s < l.groups, l.weights+s < 2^w
  rows : ∀ s < l.groups, ∀ t < l.groups, l.rowAddr s t < 2^w
  labels : ∀ c < l.cells, l.labels+c < 2^w
  demands : ∀ c < l.cells, l.demands+c < 2^w
  rowSep : ∀ s < l.groups, ∀ t < l.groups, ∀ u < l.groups, l.rowAddr s t ≠ l.weights+u
  labelSep : ∀ c < l.cells, ∀ u < l.groups, l.labels+c ≠ l.weights+u
  dataSep : ∀ c < l.cells, ∀ u < l.groups, l.demands+c ≠ l.weights+u
  /-- Only the final nonnegative weight needs a separate volume bound. -/
  weightsFit : ∀ s < l.groups, l.weight orig s < 2^w

/-- Prefixes of a nonnegative histogram are bounded by the final group word. -/
theorem value_le_weight {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hp : p ≠ .init)
    (i s : ℕ) (hi : i ≤ p.count l) : p.value l orig i s ≤ l.weight orig s := by
  have hs {i j : ℕ} (h : i ≤ j) : l.sharedTotal orig i s ≤ l.sharedTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hd {i j : ℕ} (h : i ≤ j) : l.dataTotal orig i s ≤ l.dataTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  cases p with
  | init => contradiction
  | shared =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add (hs hi) (Nat.zero_le _)
  | data =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_left (hd hi) _

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA VPVNP.BurstRAM

theorem literal_address_lt (L : Pins.Layout) {p off : ℕ} (hp : p < L.processors)
    (ho : off < L.literal) : p * L.stride + off < L.processors * L.stride := by
  have h : L.literal ≤ L.stride := by unfold Pins.Layout.stride Pins.Layout.offset; omega
  exact (Nat.add_lt_add_left (ho.trans_le h) _).trans_le
    ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.stride hp)

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteStrings
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open VPVNP.BurstRAM BorderVNP.RoutingISA

theorem tail_field_bounds (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ)
    (he : e < (d.privateRow pp j k).width) :
    d.literal - d.literal/2 ≤ (d.privateRow pp j k).offset+e ∧
      (d.privateRow pp j k).offset+e < d.literal := by
  let t := d.literal/2
  let pos := j*d.description
  let p := slice pos d.description t k
  let u := pos/t+k
  change e < p.2 at he
  have h := (mem_slice_iff pos d.description t k (p.1+e)).mp (show p.1 ≤ p.1+e ∧ p.1+e < p.1+p.2 from ⟨by omega,by omega⟩)
  change pos ≤ p.1+e ∧ _ ∧ u*t ≤ p.1+e ∧ p.1+e < u*t+t at h
  have hl : u*t ≤ p.1 := by simp [p,u,slice]
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ _ < _
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ (d.literal-t+(p.1-u*t))+e < d.literal
  have ht : t ≤ d.literal := Nat.div_le_self _ _
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing MeanChoice

/-- Interval layout sharing the chooser's processed three-word table and alphabet. -/
def chooserLayout (t : LabelIndex.Layout) (frame labels widths ordinals : ℕ) : Layout :=
  ⟨frame,t.cables,t.cableCount,labels,t.labels,widths,ordinals⟩

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedRowSetupModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Real frame and table words read by the native setup. -/
structure Layout.Loaded (l : Layout) (n : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Direction count. -/
  axes : frameField pub mem 60 = n+1
  /-- Scalar width. -/
  bc : frameField pub mem 61 = l.bc
  /-- Power table pointer. -/
  power : frameField pub mem 62 = l.power
  /-- Header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Physical blocks. -/
  blocks : mem (l.header+7) = l.blocks
  /-- Actual bank pointer. -/
  bank : mem (l.header+8) = l.bank
  /-- Every table entry used by a valid axis, including the last. -/
  powers : ∀ j ≤ n, mem (l.power+j) = l.d^j

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamRowPrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowPrepare

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public frame and secondary declaration fields needed by the team traversal. -/
structure Layout where
  /-- Base address of the public team frame. -/
  frame : ℕ
  /-- Base address of the declaration header, from frame field 63. -/
  header : ℕ
  /-- Alphabet size used to encode ordered symbol pairs. -/
  d : ℕ
  /-- Chosen coordinate of the cube. -/
  axis : ℕ
  /-- Number of selector bits preceding the crossing bits of a strict row. -/
  selectors : ℕ
  /-- Base address of the group-to-team owner table. -/
  ownerBase : ℕ
  /-- Base address of the ordered endpoint views. -/
  viewBase : ℕ
  /-- Spacing in words between consecutive endpoint views. -/
  stride : ℕ
  /-- Identifier of the team executing this traversal. -/
  teamID : ℕ

/-- The view addressed by a linear outer-loop cursor. -/
def Layout.view (l : Layout) (q : ℕ) := l.viewBase + l.stride*q

/-- The start of the crossing suffix, allowing the empty diagonal prefix. -/
def Layout.crossing (l : Layout) (q : ℕ) :=
  l.view q + if q/l.d = q%l.d then 0 else l.selectors

end Cube.TeamRowPrepare

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

/-- Enumerating a site's startup tail gives the precise public parameters and advice bytes. -/
theorem ofFn_entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) :
    List.ofFn (entryTail w n start H free) = Entry.setupBits w n start H ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,length_setupBits,List.length_ofFn]
  · intros; simp [entryTail]

variable {R r a inner : ℕ} {Edge : Type}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupPhysicalRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

variable {n d blocks K h : ℕ}

def neighborRow (s : Fin d) (t : {t : Fin d // s ≠ t}) : Symbols d :=
  if h : s < t.val then ⟨(s,t.val),h⟩ else ⟨(t.val,s),lt_of_le_of_ne (le_of_not_gt h) t.property.symm⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamRowFold
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- The public symbols corresponding to a native square-table ordinal. -/
def pairAt (d : ℕ) (q : Fin (d*d)) : Fin d × Fin d := finProdFinEquiv.symm q

/-- Numeric array lookup on in-range group indices; the default is never read
by the physical iterator. -/
def wordOwner {d : ℕ} (owner : Fin d → ℕ) (i : ℕ) := if h : i < d then owner ⟨i,h⟩ else 0

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset
open scoped BigOperators Classical

variable {w : ℕ}

/-- The deterministic table construction and both incident physical tests. -/
def routeBeforeTransmit : Code := .seq scheduleTable (.seq checkPadding checkRelays)

/-- Resource conditions on the actual decoded rows after scheduling. All destinations
are allocated beyond the scheduling arrays, and each sent range fits its source. -/
structure RouteRanges (l : TableLayout) (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- The actually selected role writes only to a fitted destination beyond the ordinal array. -/
  destinations : ∀ i < l.count, let r := tableRange l m i
    let self := directoryFrame pub m 0
    ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w
  /-- Source ranges fit their native word addresses. -/
  sources : ∀ i < l.count, let r := tableRange l m i
    r.selected (directoryFrame pub m 0) = some (some .sendData) → r.source.val+r.width.val ≤ 2^w

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA DiagonalResidueRAM

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Recover the actual bit words at the destination of the native common-prefix read. -/
theorem flatAt_of_values (hw : 0 < w) (m : Memory w) (dst : ℕ) (bits : List Bool)
    (values : ∀ i : Fin bits.length, readings m (dst+i.val) = bits[i.val].toNat) : FlatAt m dst bits := by
  intro i
  apply Fin.ext
  rw [word_val _ _ ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow hw.ne' (by decide)))]
  exact values i

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterTransmissionHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout RoutingISA Routing DiagonalResidueRAM

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The observed list records the genuine broadcast function at the fixed block. -/
theorem observed_bits (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) :
    headerBits (observed L ext fixed) (observed_length ..) = (L.exteriorEquiv ext).broadcast fixed := by
  funext i
  simp only [headerBits,observed,List.getElem_ofFn]

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketRecipe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.BurstRAM VPVNP.RAMSerialization VPVNP.MotifBase
open DiagonalResidueRAM DiagonalTallyGather

variable {n b h K s D w : ℕ}

/-- Local condition on the words a single owned cube vertex can actually read. Remote
ends and nonincident supply cables may occupy no initialized words on this team. -/
structure VertexAt (m : Memory w) (base : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : Prop where
  /-- The common selector is available at the owner. -/
  selector : ∀ j : Fin (selectorWidth n K h), (m (base+j.val)).val =
    ((VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat
  /-- The attached demand ends are local to the vertex. -/
  demand : ∀ e : Ends n, (if e.2 then stop e.1 else start e.1) = v → ∀ j,
    (m (base+demandOffset n b h K e j)).val = (x e j).toNat
  /-- Incident supply bits come either from the same group or the shared cut. -/
  supply : ∀ e : Edge (n+1), e.1=v ∨ head e=v → ∀ j,
    (m (base+supplyOffset n b h K s e j.val)).val = (z e j).toNat

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyPacketEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacketEmit

open VPVNP.BurstRAM RoutingISA

/-- The frame fields for the generated operand vectors. -/
structure Frame where
  /-- The number of owned packet vertices. -/
  count : ℕ
  /-- First input triple. -/
  triples : ℕ
  /-- Start of fixed relative recipes indexed by selector, vertex and digit. -/
  recipes : ℕ
  /-- First generated absolute bit reference. -/
  refs : ℕ
  /-- First generated row descriptor. -/
  descriptors : ℕ
  /-- Word holding literal zero. -/
  zeroAddr : ℕ
  /-- Word holding literal one. -/
  oneAddr : ℕ
  /-- Digits in every fixed lookup argument. -/
  width : ℕ
  /-- Cardinality of the cube vertex alphabet. -/
  vertices : ℕ

end DiagonalTallyPacketEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterHostPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open Crossing Physical NativeIntervals Tally VPVNP.MotifBase

variable {n d blocks b h K s : ℕ} {Team : Type*}

/-- Physical owner of the original endpoint, at the chosen grouping coordinate. -/
def endOwner (i : Fin (n+1)) (team : Fin d → Team) (dst : Bool)
    (u : Label (n+1) d × Label (n+1) d) : Team := team (if dst then u.2 i else u.1 i)

/-- The actual words supplied by the singleton and owned packet scatters at both endpoint labels. -/
structure EndBanks (i : Fin (n+1)) (team : Fin d → Team) (pack singles : Team → ℕ)
    (mem : Team → ℕ → ℕ) (single : SingleSlot n d blocks (h*b) → Bool)
    (ends : Packet n d blocks → Ends n → Fin (h*b) → Bool) (K s : ℕ) : Prop where
  /-- A retained singleton is available to each of its endpoint owners. -/
  singleton : ∀ (q : SingleSlot n d blocks (h*b)) (side : Bool),
    let t := endOwner i team side q.1.val
    mem t (singles t + (code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val) = (single q).toNat
  /-- A packet's demand bit is available in the group owning its attached cube vertex. -/
  demand : ∀ (p : Packet n d blocks) (v : Vertex n) (side : Bool) (j : Fin (h*b)),
    let t := team (vertexLabel p (if side then stop v else start v) i)
    mem t (pack t + Owned.packetIndex p*bankWidth n b h K s + demandOffset n b h K (v,side) j) =
      (ends p (v,side) j).toNat

end Cube.HostAddress

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM RoutingISA ResidueEntryInput

variable {h pin tally w : ℕ} {J : Type*} [Fintype J]

theorem bits_at (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = (bs[i.val]).toNat) :
    DiagonalTallyBits.BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨h ⟨0,by simp⟩,ih (p+1) (fun i => by
      have h' := h ⟨i.val+1,by simp⟩
      simpa [Nat.add_assoc,Nat.add_comm 1] using h')⟩

/-- The packing contract follows from the actual chronological binary words
in the dense array, including at a word boundary. -/
theorem wordsAt_of_flat (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = (xs.flatten[i.val]).toNat) :
    DiagonalTallyBits.WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bits_at m p b ?_,ih (p+b.length) ?_⟩
    · intro i
      have hb := h ⟨i.val,by simp; omega⟩
      simpa [List.getElem_append_left i.isLt] using hb
    · intro i
      have hb := h ⟨b.length+i.val,by simp only [List.flatten_cons,List.length_append]; omega⟩
      simpa [Nat.add_assoc,List.getElem_append_right] using hb

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff
open Wires

variable {k reg w r : ℕ}

/-- The fixed literal position contains the chosen advice bit even when the site
omits one or both of the optional metadata fields. -/
theorem payload_advice {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free)[prefixCapacity r k reg w n]? = some advice := by
  let pref := sitePrefix pub H limit burst start j e n
  let cap := prefixCapacity r k reg w n
  have hl : (pref ++ List.replicate (cap-pref.length) false).length = cap := by
    have h := sitePrefix_length_le pub H limit burst start j e n
    simp [cap,pref]; omega
  change (((pref ++ List.replicate (cap-pref.length) false) ++ [advice]) ++ List.ofFn free)[cap]? = _
  rw [List.append_assoc, List.getElem?_append_right hl.le, hl, Nat.sub_self]
  rfl

/-- Reading the pinned site-specific fields as one finite bit array recovers their original order. -/
theorem ofFn_payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    List.ofFn (payloadBits pub H limit burst start j e n advice free) =
      payload pub H limit burst start j e n advice free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, payload_length]
  · intros; simp [payloadBits]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterSingletonRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Positions in the actual bank interval, using the current row's group equality. -/
def singlePositions (same : Bool) (bs : List Bool) : List Position :=
  bs.map (if same then Position.localBit else Position.crossing)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterAssignment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Crossing Physical VPVNP.MotifBase
open scoped Classical

variable {n d blocks b h K s D : ℕ} {Team : Type*}

/-- One actual payload bit after fixing the selector tuple. Supply lanes use the
selector-dependent width, so unoccupied slots of the physical bank add no choices. -/
abbrev BitIndex (b s : ℕ) (u : Packet n d blocks → Selector n K h) :=
  SingleSlot n d blocks (h*b) ⊕ (Packet n d blocks × Ends n × Fin (h*b)) ⊕
    (Σ p : Packet n d blocks, Σ e : Edge (n+1), Fin (payload (onEdge s) (u p).2 e))

/-- A shared unordered symbol row or an executing private team. -/
abbrev Region (d : ℕ) (Team : Type*) := Sym2 (Fin d) ⊕ Team

/-- Select the abstract vertex at the appropriate end of an antipodal demand wire. -/
def endVertex (e : Ends n) : Vertex (n+1) := if e.2 then stop e.1 else start e.1

/-- Each bit has one routing destination. A crossing supply or singleton uses one common
list even if both endpoint groups belong to the same team. -/
def route {u : Packet n d blocks → Selector n K h} (i : Fin (n+1)) (owner : Fin d → Team) :
    BitIndex b s u → Region d Team
  | .inl z => if z.1.val.1 i = z.1.val.2 i then .inr (owner (z.1.val.1 i))
    else .inl (itemRow i (.inr z))
  | .inr (.inl (p,e,_)) => .inr (owner (vertexLabel p (endVertex e) i))
  | .inr (.inr ⟨p,e,_⟩) => if e.2 = i then .inl (itemRow i (.inl p : Item n d blocks (h*b)))
    else .inr (owner (vertexLabel p e.1 i))

/-- Payload supplied by each common row and private owner, with its exact finite physical indices. -/
abbrev Choices (b s : ℕ) (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :=
  (r : Region d Team) → {k : BitIndex b s u // route i owner k = r} → Bool

/-- The payload lookup always uses the unique owner of this physical bit. -/
def lookup {u : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {owner : Fin d → Team}
    (choices : Choices b s u i owner) (k : BitIndex b s u) : Bool :=
  choices (route i owner k) ⟨k,rfl⟩

variable {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReferencePacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

variable {w d : ℕ}

/-- Reading the addressed advice bit in the reference field returns its genuine index bit. -/
theorem ReferencePacket.reference_at (p : ReferencePacket w d) (i : Fin d) :
    p.bits[p.offset+i.val]? = some (p.reference i) := by
  rw [ReferencePacket.bits,List.getElem?_append_right (by rw [packetPrefix_length]; omega),
    packetPrefix_length,Nat.add_sub_cancel_left]
  simp

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPacketFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- Each installed ordinary field is the actual next public scalar operand. -/
theorem boot_field {w : ℕ} (pub : Arg → Word w) (mem : Memory w) (i : ℕ) (hi : i < 31) :
    frameField (readings pub) (readings (bootMemory pub mem 31)) i =
      frameField (fun _ => 0) (operand pub) i := by
  have word : bootMemory pub mem 31 ((pub 0).val+i) = pub (Fin.ofNat 32 (i+1)) := by
    unfold bootMemory
    split
    · apply congrArg pub
      apply Fin.ext
      simp only [Fin.val_ofNat, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega : i+1 < 32)]
    · rename_i h
      exact False.elim (h (by omega))
  simpa only [frameField, Nat.zero_add, operand, readings] using congrArg Fin.val word

/-- The shared stride and number of input sites agree in the broadcast and pin layouts. -/
theorem PacketFrame.input_extent {L : Layout} {f : BroadcastFrame} {A : AdviceLayout}
    {words w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A words w pub mem) :
    L.processors * L.stride = f.processors * f.stride := by
  obtain ⟨_,ts,p,l,k,_,_⟩ := h.broadcast
  rw [← h.pins.processors,p,Layout.stride,Layout.offset,← h.pins.literal,l,←h.pins.teams,ts,←h.pins.link,k,
    BroadcastFrame.stride]
  congr 1
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterCrossKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.MotifBase

variable {n h K s : ℕ}

/-- One active bit of the chosen cut in a selected packet. -/
abbrev CrossLane (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :=
  Σ v : Vertex (n+1), Fin (payload (onEdge s) u.2 (v,i))

/-- Decode the finite slot only when it is a selected bit in the chosen direction. -/
def crossKey {b : ℕ} (u : Selector n K h) (i : Fin (n+1)) : BodySlot n b h s → Option (CrossLane u i s)
  | .inl _ => none
  | .inr ((v,k),j) =>
    if k=i then if hj : j.val < payload (onEdge s) u.2 (v,i) then some ⟨v,⟨j.val,hj⟩⟩ else none else none

/-- The active cut lanes in the precise order in which the native body reads them. -/
def crossKeys (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) : List (CrossLane u i s) :=
  (List.finRange (bodyWidth n b h s)).filterMap fun j => crossKey u i ((bodyOrder n b h s).symm j)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding
variable {w u o b : ℕ}

/-- Existing core, tally, cube and placement-frame operands retain their selected
values when the geometry fields are filled. -/
theorem fields_other (old : Fin 81 → Word w) (fresh u k o b off ell : ℕ) (j : Fin 81)
    (other : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
    fields old fresh u k o b off ell j = old j := by
  unfold fields
  split <;> simp_all

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPacketOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The concrete encoding of all required scalar values discharges the pure public-frame
premise of the boot/gather/install theorem. -/
theorem PacketOperands.packetFrame {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    PacketFrame B.layout B.broadcast B.advice B.entryWords w (fun _ => 0) (operand (B.bank other)) := by
  have h (i : Arg) (x : ℕ) (claim : B.value w i.val = some x) (mem : x ∈ B.values w) :
      readings (B.bank other) i = x := read_claim B other i claim (room _ mem)
  constructor
  · unfold BroadcastFrame.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values,PacketOperands.broadcast])
  · constructor
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold AdviceLayout.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold ExtendedFrame.Loaded
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])

variable {R r reg w a : ℕ}

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnitRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter

/-- The physically placed reference packet includes every bit of every frame word,
and all the bits of the distinguished index. -/
theorem ReferencePacket.dimensions_le {w d count : ℕ} (p : ReferencePacket w d)
    (room : p.bits.length ≤ count) : w ≤ count ∧ d ≤ count := by
  rw [ReferencePacket.bits_length,ReferencePacket.offset,Nat.mul_add] at room
  omega

open VPVNP BurstRAM
open scoped Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedReaderKeep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM TeamContraction.ProcessorSlots

/-- The team selector and the four ordinary operands of the chosen matrix reader. -/
def readerControls : List ℕ := [0,19,28,29,30]

/-- The team selector, reader operands and packed gate advice survive from boot.
The two indexed inputs survive from the actual substituted and live pin snapshot. -/
structure ReaderKept {w : ℕ} (A : StartupArena) (entryWords indexBits : ℕ)
    (boot postPin final : Memory w) : Prop where
  control : ∀ k ∈ readerControls, final (A.frame+k)=boot (A.frame+k)
  dense : ∀ i < entryWords*w, final (A.dense+i)=boot (A.dense+i)
  row : ∀ i < indexBits, final (A.ibase+i)=postPin (A.ibase+i)
  col : ∀ i < indexBits, final (A.hbase+i)=postPin (A.hbase+i)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedVertexCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Store the directory count in its public frame word. -/
def publishVertexCount {w : ℕ} (m : Memory w) (frame count : ℕ) : Memory w :=
  Function.update m (frame+46) (Fin.ofNat (2^w) count)

variable {w : ℕ}

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativePreparedRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Transmission
open scoped BigOperators Classical

variable {w : ℕ}

/-- Public geometry, interval layout and group emission before the four native routing stages. -/
def beforeRoute (epochs groups : Code) : Code := .block [epochs,Packing.Directory.ISA.program,groups]

variable (epochs groups arguments : Code) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (pre : Runs pub mac (beforeRoute epochs groups) s m es t mt)
    (det : (beforeRoute epochs groups).deterministic = true)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingTeamAgreement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The original processor, field, source offset and width of a candidate are
independent of the RAM values read by the placement tables. -/
theorem source_parts (d : Layout) (p l p' l' : ℕ → ℕ × ℕ) (i : ℕ) :
    let a := d.row p l i
    let b := d.row p' l' i
    (a.team,a.processor,a.field,a.offset,a.width) = (b.team,b.processor,b.field,b.offset,b.width) := by
  simp only [Layout.row]
  split <;> rfl

/-- The ordered compact row lists agree as soon as all genuine destination
keys agree, including runs where unused final-slice reads differ. -/
theorem Layout.directory_congr_keys (d : Layout) (p l p' l' : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (keys : ∀ k, d.keyPlacement p l k = d.keyPlacement p' l' k) :
    d.directory p l = d.directory p' l' := by
  let z : ℕ → ℕ × ℕ := fun _ => (0,0)
  let positive (i : ℕ) := decide (0 < (d.row z z i).width)
  have same (pp lp : ℕ → ℕ × ℕ) : (fun (r : Row) => decide (0 < r.width)) ∘ d.row pp lp = positive := by
    funext j
    exact congrArg (fun w => decide (0<w)) (OAI.Computability.BorderVNP.Packing.Directory.width_eq d pp lp j)
  simp only [Layout.directory,List.filter_map,same]
  apply List.map_congr_left
  intro i hi
  obtain ⟨range,h⟩ := List.mem_filter.mp hi
  have inRange := List.mem_range.mp range
  have nonzero : 0 < (d.row z z i).width := of_decide_eq_true h
  obtain ⟨k,_,occ⟩ := OAI.Computability.BorderVNP.Packing.Directory.slot_exists d bounds ⟨i,inRange⟩ 0 nonzero
  obtain ⟨hc,hs⟩ := occ p l
  obtain ⟨hc',hs'⟩ := occ p' l'
  have cell : (d.row p l i).cell = (d.row p' l' i).cell := hc.trans ((congrArg Prod.fst (keys k.1)).trans hc'.symm)
  have slot : (d.row p l i).slot = (d.row p' l' i).slot := by
    simpa only [Nat.add_zero] using hs.trans ((congrArg (fun v : ℕ × ℕ => v.2+k.2.val) (keys k.1)).trans hs'.symm)
  have src := source_parts d p l p' l' i
  generalize d.row p l i = a at src cell slot ⊢
  generalize d.row p' l' i = b at src cell slot ⊢
  cases a
  cases b
  simpa only [Row.mk.injEq,Prod.mk.injEq] using
    (show _ from by simp only [Prod.mk.injEq] at src; exact ⟨src.1,src.2.1,src.2.2.1,src.2.2.2.1,cell,slot,src.2.2.2.2⟩)

end Packing.Directory

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k w W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNativeDemandRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

local notation "coords" => destination N cell edgeID portID dir old live gap

local notation "pp" => privatePair N cell edgeID portID dir old live gap
local notation "lp" => livePair N cell edgeID portID dir old live gap

theorem keyPair (k : dir.DestinationKey) : dir.keyPlacement pp lp k = pair coords k := by
  cases k with
  | inl j => exact dite_eq_left j.isLt
  | inr p =>
    have val : (finProdFinEquiv p).val = p.1.val*dir.sites+p.2.val := by
      simp only [finProdFinEquiv_apply_val]; ring
    change lp (p.1.val*dir.sites+p.2.val) = _
    rw [←val]
    simp only [livePair,dite_eq_left (finProdFinEquiv p).isLt,Fin.eta,Equiv.symm_apply_apply]

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowGeometrySpace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- Row setup fields after the secondary header installation and power-table boot. -/
def rowLayout (stat : Inputs) (b h power : ℕ) : OwnedRowSetup.Layout :=
  ⟨stat.d,stat.blocks,h*b,power,stat.header,stat.packetBase⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArenaFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Fields outside the joint cube allocation still come from their own
geometry, tally or host-task address vector. -/
theorem Layout.extension_other {w : ℕ} (l : Layout) (old : Fin 81 → Word w) (i : Fin 81)
    (h : l.operand (31+i.val)=none) : l.extension old i = old i := by
  simp [extension,h]

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- The power-table extent follows the entire local checker and lies within
the actual post-geometry cube allocation. -/
theorem arenaExtents (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.packetEnd ∧ a.singleBank ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.stop := by
  refine ⟨by simp [CubeArena.Layout.packetEnd,bankStop],?_,?_⟩
  · dsimp [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
      CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,
      CubeArena.Layout.nodes,CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase]
    omega
  · dsimp [CubeArena.Layout.stop,CubeArena.Layout.cellBank,CubeArena.Layout.pairBase,
      TableLayout.reserveEnd,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,
      CubeArena.Layout.pairDirectory,CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,
      CubeArena.Layout.groupWeights]
    omega

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedArenaFacts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources VPVNP.BurstRAM

/-- Native fixed-length selector spelling for every distinct symbol row of the arena. -/
def Layout.rowSelectorBits (a : Layout) := a.header.volume a.n (selectorWidth a.n a.K a.h)

/-- The true selector-prefix field equals the number of raw selector bits used
by the side iterator. -/
theorem Layout.rowSelectorBits_eq (a : Layout) : a.rowSelectorBits =
    2*a.header.blocks*(a.header.d.choose 2)^a.n*
      VPVNP.MotifWidths.selectorBits a.K (Fintype.card (Edge (a.n+1))) a.h := by
  simp [rowSelectorBits,CubeHeaderInstall.Inputs.volume,selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderGeometryRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.DeclarationBits PackedHistoryCircuit
open TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- The two consecutive native stages that materialize the public declaration
before any group loads or team assignments are computed. -/
def prepare (n selectorWidth : ℕ) : RoutingISA.Code := .seq (install n selectorWidth) HeaderDecode.program

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArenaPreserveGroups
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube

/-- All public group tables start after the secondary header, packet and vertex banks. -/
theorem Layout.group_order (a : Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.publicBase ≤ a.cableMean ∧
    a.publicBase ≤ a.dataMean ∧ a.publicBase ≤ a.widthBase ∧ a.publicBase ≤ a.ordinalBase ∧
    a.publicBase ≤ a.powerBase ∧ a.powerBase+(a.n+1) ≤ a.groupWeights ∧
    a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase ∧
    a.ownerBase ≤ a.pairDirectory ∧ a.pairDirectory ≤ a.hostDirectory ∧ a.hostDirectory ≤ a.records := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,Layout.heads,Layout.nodes,Layout.demands,
    Layout.cableMean,Layout.dataMean,Layout.widthBase,Layout.ordinalBase,Layout.powerBase,Layout.groupWeights,
    Layout.teamTotals,Layout.ownerBase,Layout.pairDirectory,Layout.hostDirectory,Layout.records]
  omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots TeamContraction.JointHeader

/-- The allocations installed by the two overlays agree on each extended
word outside the report-specific fields. -/
theorem Layout.report_other (l : Layout) (raw team subt : ℕ) (old : ℕ → ℕ) (i : ℕ)
    (other : i ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.reportFields raw team subt old i = old i := by
  simp only [reportFields,DiagonalTallyAllocation.AfterTasks.frameFields]
  split
  all_goals first | exact (other (by decide)).elim | skip
  split <;> first | exact (other (by decide)).elim | rfl

/-- A report-unclaimed word comes directly from the geometric cube overlay. -/
theorem Layout.extension_cube {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (i : Fin 81) (report : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.extension raw team subt old i = l.cube.extension old i := by
  let prev : ℕ → ℕ := fun k ↦ (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  change TeamTapeInputEmit.word w (l.reportFields raw team subt prev (31+i.val)) = _
  rw [l.report_other raw team subt prev _ report]
  have idx : (⟨min (31+i.val-31) 80,by omega⟩ : Fin 81)=i := by
    apply Fin.ext
    have := i.isLt
    dsimp
    omega
  dsimp only [prev]
  rw [idx]
  exact Fin.ext (by simp [TeamTapeInputEmit.word])

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedGeometryPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2200000 in
/-- Installing the directory in the supplied old words before building a signed
task gives the same 81-word array as the physical directory and cube overlays.
Every surviving old word is preserved at its original address. -/
theorem signed_routing_extension (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells raw team subtotalWidth : ℕ) :
    task.extension raw team subtotalWidth (routingExtension old D origin edges cells) =
      task.cube.extension (routingExtension (task.extension raw team subtotalWidth old) D origin edges cells) := by
  have repack (v : Word w) : TeamTapeInputEmit.word w v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  funext i
  fin_cases i <;> first | rfl | exact repack _

/-- The geometry packet's pinned input vector, including the routing words,
is exactly the signed extension read by native demand publication. -/
theorem signed_geometry_packet (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells raw team subtotal fresh profile gates outputs width off ell : ℕ) :
    Allocation.fields
      (pinFields (task.extension raw team subtotal (routingExtension old D origin edges cells))
        (Allocation.stop fresh profile gates outputs width w) task.cube.header.d (task.cube.n+1)
        (task.cube.h*task.cube.b) task.cube.header.blocks profile
        (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s))
      fresh profile gates outputs width off ell =
      signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs width off ell := by
  rw [signed_routing_extension]
  rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativePositivePacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open BorderVNP.Cube CellMacro.Generator

variable {dim box lanes selectors symbols w d : ℕ}

/-- Measured continuation evidence on the actual startup and pin state. -/
structure PositiveContinuation (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (n : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {k : ℕ} (E : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) s m) (used limit : ℕ) where
  /-- Packed private inputs on the true native directory. -/
  cells : ∀ b (p : SignedPreps id pub mac gen n s m E b), GeneratedCells gen n pub p.val.2.2
  /-- Actual allocation of all rows read by private cell calls. -/
  room : ∀ b (p : SignedPreps id pub mac gen n s m E b), let f := CellDispatch.Frame.ofMemory pub p.val.2.2
    f.base+3*f.count ≤ 2^w
  /-- The real phase costs fit the original cutoff with the startup already charged. -/
  window : SignedStageWindow id pub mac gen n s m E used limit

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallySignedFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyMaterialize
open DiagonalTallyCellReports

/-- Length-only scalar seed prior to the lookup and suffix program. Their native
frame-35 update supplies the remaining realized count. -/
structure SelectedSeed {w : ℕ} (post : AfterTasks) (pub : Arg → Word w) (m : Memory w)
    (raw dim teams team width : ℕ) : Prop where
  /-- Physical dimension and static local-bank endpoint. -/
  dimensions : (m ((pub 0).val+33)).val=dim ∧ (m ((pub 0).val+34)).val=post.localBase
  /-- The common raw fields and native team word. -/
  common : (m ((pub 0).val+36)).val=raw ∧ (m ((pub 0).val+38)).val=teams ∧
    (m ((pub 0).val+39)).val=team ∧ (m ((pub 0).val+40)).val=width
  /-- Physical descriptor pointer and the uniform machine word width. -/
  words : (m ((pub 0).val+44)).val=post.descriptors ∧ (m ((pub 0).val+101)).val=w

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteCalibratedPreparation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

/-- The common native table fixes both routed directions of every physical block.
The header length is chosen before scheduling and is independent of its payload. -/
def scheduledWire {N r link : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (header : ℕ)
    (teams : N = tab.teams) (enough : 2 < tab.teams)
    (fits : ∀ x y, header+legLoad enough (tab.widthMatrix row) x y+legLoad enough (tab.widthMatrix row) y x ≤ r*link) :
    WireLayout N r link := by
  subst N
  exact ⟨enough,tab.widthMatrix row,header,fun b => fits b.val.1 b.val.2⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPhysicalPinStart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}

/-- Every team can reach its private call boundary on the same exterior.
This asks nothing about its eventual private checks or its residue value. -/
def PinStart.jointSupport (id : TableEntry axes b h K s → ℕ) (T : Fin (R+1) → PinStart gen n w) : Prop :=
  ∀ u, Nonempty ((T u).Prefix id)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedPublishedWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open Cube.MeanChoice Cube.Tally Directory.PrivateBank
open scoped Classical

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

/-- The measured label-directory memory realizes the specified common network rows and destinations. -/
def PublishedRowPlacement {w n c : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network n P bits)
    (cell : N.Site → Fin c) (recv : A → Fin c) (size : A → ℕ) (frame : ℕ) (m : Memory w) : Prop :=
  let L := LabelIndex.layout frame (readings m)
  ∃ (cnt : L.cells=c) (ends : Endpoints L (readings m)) (cables : N.CrossingEdge cell ↪ Fin L.cableCount)
    (orders : A ≃ Fin L.deliveryCount), RowPlacement (networkRows N cell recv size) (fromTables L (readings m) ends)
       (finCongr cnt.symm) (cables.sumMap orders.toEmbedding)

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  (R X : ℕ) (start : Memory w)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  {ad : AdviceLayout} {f : BroadcastFrame}

variable (rep liveRep : ℕ → ℕ × ℕ)
    (ref : Directory.BankPlacement dir rep liveRep _ (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)) (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description)))

variable (recv : Fin (dir.directory rep liveRep).length → Fin task.cube.cells)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end


