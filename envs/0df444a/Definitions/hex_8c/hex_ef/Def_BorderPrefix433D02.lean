-- Prove2me | Definitions.hex_8c.hex_ef.Def_BorderPrefix433D02
-- name    : BorderPrefix433D02
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T21:03:53.043576+00:00
-- url     : https://prove2.me/theorems/8cefca12-0694-5d27-897a-f5907c56d56f
-- title:
--   Inputs and image directories for transmitting a packet
-- statement:
--   The pin inputs, packet words and source regions specify the physical placement of the image directory and its data columns. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TransmissionImageDirectory.lean

import Mathlib
import Definitions.hex_50.hex_07.Def_BorderPrefix433D01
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
-- OAI.Computability.BorderVNP.CubeConditioning
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

def combine (p q : Pattern C L) : Pattern C L :=
  ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩

/-- Conditional joint probability for a pair of bit-patterns. -/
noncomputable def jointChance (p q : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then pinnedChance (combine p q) s x else 0

omit [Fintype L] [Nonempty L] in
theorem combined_hit (p q : Pattern C L) (y : C → L) :
    hit p y * hit q y =
      if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then hit (combine p q) y else 0 := by
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · have iff : (∀ c ∈ (combine p q).sites, y c = (combine p q).value c) ↔
        (∀ c ∈ p.sites, y c = p.value c) ∧ (∀ c ∈ q.sites, y c = q.value c) := by
      constructor
      · intro h
        refine ⟨fun c hcp ↦ by simpa [combine,hcp] using h c (mem_union_left _ hcp), ?_⟩
        intro c hcq
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp,hc c (mem_inter.mpr ⟨hcp,hcq⟩)] using h c (mem_union_right _ hcq)
        · simpa [combine,hcp] using h c (mem_union_right _ hcq)
      · rintro ⟨hp,hq⟩ c h
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp] using hp c hcp
        · simpa [combine,hcp] using hq c ((mem_union.mp h).resolve_left hcp)
    simp only [hit, iff]; split_ifs <;> simp_all
  · simp only [hc, ↓reduceIte, hit]
    split_ifs with hp hq
    · exact (hc (fun c h ↦ (hp c (mem_inter.mp h).1).symm.trans (hq c (mem_inter.mp h).2))).elim
    all_goals simp

/-- The joint conditional mean reads only the union of the two endpoint sets. -/
theorem expect_pinned_product (p q : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y) * hit q (fill s x y)) = jointChance p q s x := by
  simp_rw [combined_hit]
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · simp only [jointChance,ite_eq_left hc,expect_pinned_hit]
  · simp only [jointChance,ite_eq_right hc,Fintype.expect_const]

/-- After conditioning on fixed cell labels, patterns with disjoint endpoint sets
still have zero covariance. -/
theorem pinned_independent (p q : Pattern C L) (s : Finset C) (x : C → L)
    (hd : Disjoint p.sites q.sites) :
    jointChance p q s x = pinnedChance p s x * pinnedChance q s x := by
  rw [← expect_pinned_product]
  simp_rw [split_hit]
  have hfree : Disjoint (freePart p s).sites (freePart q s).sites :=
    hd.mono sdiff_subset sdiff_subset
  by_cases hp : ∀ c ∈ p.sites ∩ s, x c = p.value c <;>
    by_cases hq : ∀ c ∈ q.sites ∩ s, x c = q.value c <;>
      unfold pinnedChance
  · simp only [ite_eq_left hp,ite_eq_left hq]
    exact expect_hit_mul _ _ hfree
  · simp only [ite_eq_right hq,mul_zero,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]

variable {E : Type*} [Fintype E]

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingMessages
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

variable {R : ℕ}

theorem pairBits_swap (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u w v : Fin R) :
    pairBits hR u w v (demand width u w) = pairBits hR w u v (demand width w u) := by
  by_cases h : u = w
  · subst w
    rfl
  · rw [pairBits, pairBits, dite_eq_left h, dite_eq_left (Ne.symm h)]
    simp only [demand, ite_eq_right h, ite_eq_right (Ne.symm h), min_comm w u, max_comm w u]
    simp_rw [relay_swap hR h]

/-- The other hop of a transmission, as inspected by its relay `v`. -/
def otherHop (hR : 2 < R) (width : Fin R → Fin R → ℕ) {u v : Fin R}
    (p : Hop hR width u v) : Hop hR width p.1 v :=
  ⟨u, ⟨p.2.val, (pairBits_swap hR width u p.1 v) ▸ p.2.property⟩⟩

variable {Header Pad : Type*}

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

theorem reconstruct (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (b : SourceBits d pp lp team) : ∃ a : SourceSlots d, decode d team a = (b.1.val,b.2.val) := by
  obtain ⟨i,e⟩ := b
  let row := d.row pp lp i
  have he := e.isLt
  change e.val < (if row.team = team then row.width else 0) at he
  by_cases hteam : row.team = team
  · have hwidth : e.val < row.width := he.trans_eq (ite_eq_left hteam)
    by_cases priv : i.val < 2*d.entries
    · let j := i.val/2
      let k := i.val%2
      have er : row = d.privateRow pp j k := by simp only [row,Layout.row,priv,ite_true,j,k]
      have hr : row.processor < d.processors := by
        rw [er]
        exact Nat.mod_lt _ hp
      have hh := d.recover_privateRow pp j k e.val (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      let a : SourceSlots d := .inl (⟨row.processor,hr⟩,⟨row.offset+e-(d.literal-d.literal/2),ht⟩)
      refine ⟨a,?_⟩
      change d.recoverPrivate team row.processor _ = _
      exact ((congrArg (fun t => d.recoverPrivate t row.processor (row.offset+e-(d.literal-d.literal/2))) hteam.symm).trans hback).trans (Prod.ext (Nat.div_add_mod i.val 2) rfl)
    · let j := i.val-2*d.entries
      let k := d.literal/d.block+2
      let u := j/k
      let a := u/d.fields
      let t := a/d.processors
      let p := a%d.processors
      let f := u%d.fields
      let step := j%k
      have er : row = d.liveRow lp t p f step := by simp only [row,Layout.row,priv,ite_false,t,p,f,step,a,u,j,k]
      have hh := d.recover_liveRow lp t p f step e.val hb (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      have hr : row.processor < d.processors := er ▸ Nat.mod_lt _ hp
      have hfield : row.field < d.fields := er ▸ Nat.mod_lt _ hf
      let s : SourceSlots d := .inr (⟨row.processor,hr⟩,⟨row.field,hfield⟩,⟨row.offset+e,ht⟩)
      refine ⟨s,?_⟩
      change d.recoverLive team row.processor row.field (row.offset+e) = _
      exact ((congrArg (fun t => d.recoverLive t row.processor row.field (row.offset+e)) hteam.symm).trans hback).trans (Prod.ext (liveReencode d i.val (by omega)) rfl)
  · exact (Nat.not_lt_zero _ (he.trans_eq (ite_eq_right hteam))).elim

/-- Source bits carried by the actual compact directory inject into the distinct
processor-tail and literal/extra field positions within their source team. -/
theorem Layout.outgoing_bound (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    (∑ i : Fin d.candidates, if (d.row pp lp i).team = team then (d.row pp lp i).width else 0) ≤
      d.processors*(d.literal/2) + d.processors*(d.fields*d.literal) := by
  classical
  let addr (b : SourceBits d pp lp team) := Classical.choose (reconstruct d pp lp team hp hf hb b)
  have inv (b : SourceBits d pp lp team) : decode d team (addr b) = (b.1.val,b.2.val) :=
    Classical.choose_spec (reconstruct d pp lp team hp hf hb b)
  have hinj : Function.Injective addr := by
    rintro ⟨i,e⟩ ⟨j,f⟩ eq
    have h := (inv ⟨i,e⟩).symm.trans ((congrArg (decode d team) eq).trans (inv ⟨j,f⟩))
    have hij : i = j := Fin.ext (congrArg Prod.fst h)
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd h))
  simpa only [SourceBits,SourceSlots,Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_prod] using Fintype.card_le_of_injective addr hinj

/-- The same outgoing bound holds when summed directly over the populated rows read
by the router. This gives at most twice the team's literal width for one source field
and at most three times that width when the additional pinned field is present. -/
theorem Layout.populated_outgoing (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    ((d.directory pp lp).map fun r => if r.team = team then r.width else 0).sum ≤
      (d.fields+1)*(d.processors*d.literal) := by
  let cost (r : Row) := if r.team = team then r.width else 0
  have del (xs : List Row) :
      ((xs.filter fun r => 0 < r.width).map cost).sum = (xs.map cost).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : 0 < x.width
      · simp [h,ih]
      · have h0 : x.width = 0 := by omega
        simp [ih,cost,h0]
  have eq : ((d.directory pp lp).map cost).sum =
      ∑ i : Fin d.candidates, cost (d.row pp lp i) := by
    rw [directory,del,List.map_map,Finset.sum_fin_eq_sum_range]
    rw [← List.sum_toFinset (cost ∘ d.row pp lp) List.nodup_range, List.toFinset_range]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  change ((d.directory pp lp).map cost).sum ≤ _
  rw [eq]
  calc
    _ ≤ _ := d.outgoing_bound pp lp team hp hf hb
    _ ≤ d.processors*d.literal+d.processors*(d.fields*d.literal) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_self ..)) _
    _ = _ := by ring

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

namespace BankPlacement

variable {d : Layout} {pp lp : ℕ → ℕ × ℕ} {A : Type*} [Fintype A] {cells : ℕ}
    {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)

/-- Send the logical word and lane to its actual typed bank index. -/
def slot (x : d.DestinationSlot) : (a : A) × Fin (width a) :=
  ⟨place.key x.1, x.2.cast (place.width_eq x.1).symm⟩

/-- The lowered absolute destination equals the injective typed slab address of the
private or live bit recovered from the true source candidate. -/
theorem deliveredAt_eq (bound : d.DestinationBounds) (origin stride : ℕ) (b : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride b = DataSlabs.address cell id width origin stride
      (place.slot (d.destinationKey pp lp bound (d.rawBit pp lp b))) := by
  let x := d.rawBit pp lp b
  let y := d.destinationKey pp lp bound x
  have row := d.populatedRow pp lp b.1
  obtain ⟨hc,hl⟩ := d.destinationKey_placement pp lp bound x
  change (d.row pp lp x.1).cell = (d.keyPlacement pp lp y.1).1 at hc
  change (d.row pp lp x.1).slot+b.2.val = (d.keyPlacement pp lp y.1).2+y.2.val at hl
  rw [place.entry] at hc hl
  change origin+((d.directory pp lp)[b.1.val]).cell*stride+((d.directory pp lp)[b.1.val]).slot+b.2.val =
    origin+(cell (place.key y.1)).val*stride+DataSlabs.base cell id width (place.key y.1)+y.2.val
  rw [congrArg Row.cell row, congrArg Row.slot row]
  change origin+(d.row pp lp x.1).cell*stride+(d.row pp lp x.1).slot+b.2.val = _
  rw [hc, Nat.add_assoc, hl, ← Nat.add_assoc]

include place

/-- Every actual delivery lane lies below the end of the complete allocated data bank. -/
theorem deliveredAt_lt (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (x : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride x < origin+cells*stride := by
  rw [place.deliveredAt_eq bound]
  generalize place.slot (d.destinationKey pp lp bound (d.rawBit pp lp x)) = y
  obtain ⟨a,i⟩ := y
  have h := (Nat.add_lt_add_left i.isLt (DataSlabs.base cell id width a)).trans_le
    ((DataSlabs.base_end_le cell id width a).trans (room _))
  have ht := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (cell a).isLt)
  rw [Nat.succ_mul] at ht
  change origin + (cell a).val * stride + DataSlabs.base cell id width a + i.val < _
  omega

end BankPlacement
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupRawExact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Count the padded ordered wires with at least one endpoint in the group. -/
theorem groupRaw_eq {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :
    groupRaw S i s = S * d^n * (2*d^(n+1) - d^n) := by
  let inside := fun u : Label (n+1) d => u i = s
  let A := univ.filter inside
  let B := univ.filter fun u => ¬inside u
  have ha : A.card = d^n := card_fixed_symbol i s
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  have hab : d^n + B.card = d^(n+1) := by
    simpa only [← ha, A, B, card_univ, hc] using card_filter_add_card_filter_not (s := univ) inside
  let ends := fun u : Label (n+1) d => ∑ v : Label (n+1) d, if u i = s ∨ v i = s then S else 0
  have hA : (∑ u ∈ A, ends u) = A.card * (d^(n+1)*S) := by
    have h u (hu : u ∈ A) : ends u = d^(n+1)*S := by
      have hi : u i = s := (mem_filter.mp hu).2
      simp [ends,hi,hc]
    simp only [sum_congr rfl h, sum_const, nsmul_eq_mul, Nat.cast_id]
  have hB : (∑ u ∈ B, ends u) = B.card * (d^n*S) := by
    have h u (hu : u ∈ B) : ends u = d^n*S := by
      have hi : u i ≠ s := (mem_filter.mp hu).2
      simp only [ends,hi,false_or]
      rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_fixed_symbol]
    simp only [sum_congr rfl h, sum_const, nsmul_eq_mul, Nat.cast_id]
  change ∑ u, ends u = _
  rw [← sum_filter_add_sum_filter_not univ inside ends, hA, hB, ha,
    show 2*d^(n+1)-d^n = d^(n+1)+B.card by omega]
  ring

namespace Physical

variable {n d blocks width : ℕ}

end Physical

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

theorem readFrameNat {d a b : Reg} (ha : a ≠ b) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d a b f).evalNat pub mem s =
      Function.update (Function.update (Function.update s b f.val) a (pub 0 + f.val)) d
        (frameField pub mem f.val) := by
  simp [readFrame, Code.block, Code.evalNat, addressOp, frameField, Function.update_comm ha,
    ha]

/-- The evaluator scratch registers 62 and 63 hold the frame address and field offset. -/
theorem readFrameFixed (d : Reg) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).evalNat pub mem s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (pub 0 + f.val)) d
        (frameField pub mem f.val) :=
  readFrameNat (by decide) f pub mem s

/-- Symbolic calculation at the output of the physical-address fragment. -/
theorem physicalAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    physicalAddress.evalNat pub mem s 48 =
      physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
        (frameField pub mem 3) (frameField pub mem 4) (s 30) (s 31) := by
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, readFrameFixed, Code.evalNat,
      addressOp, physicalBitAddress, side, Nat.mul_comm, Nat.add_comm]

/-- The table address uses the true triple-prefix and oriented total read from
memory and then the physical layout at the calling end of the link. -/
theorem legAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    legAddress.evalNat pub mem s 48 = routedAddress pub mem (s 32) (s 33) (s 34) (s 35) := by
  by_cases reverse : s 33 < s 32 <;> by_cases localEnd : frameField pub mem 0 = s 32 <;>
    simp (config := { decide := true }) [legAddress, Code.block, readFrameFixed, Code.evalNat,
      physicalAddress_evalNat, pairAddress, tripleAddress, addressOp, routedAddress, legPosition,
      pairIndex, tripleIndex, reverse, localEnd]

/-- The endpoint code chooses the scheduled relay and passes the quotient, with
both skipped endpoint numbers interpreted in increasing order. -/
theorem endpointAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    endpointAddress.evalNat pub mem s 48 =
      routedAddress pub mem (frameField pub mem 0)
        (endpointRelay (frameField pub mem 1) (frameField pub mem 0) (s 30) (s 31))
        (s 30) (s 31 / (frameField pub mem 1 - 2)) := by
  by_cases side : frameField pub mem 0 < s 30
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < frameField pub mem 0 <;>
      by_cases second : Routing.skip (frameField pub mem 0) (s 31 % (frameField pub mem 1 - 2)) < s 30 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameFixed, Code.evalNat,
        legAddress_evalNat, skipRegister, addressOp, endpointRelay, min_eq_left side.le, max_eq_right side.le,
        Routing.skip, side, first, second]
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < s 30 <;>
      by_cases second : Routing.skip (s 30) (s 31 % (frameField pub mem 1 - 2)) < frameField pub mem 0 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameFixed, Code.evalNat,
        legAddress_evalNat, skipRegister, addressOp, endpointRelay, min_eq_right (le_of_not_gt side),
        max_eq_left (le_of_not_gt side), Routing.skip, side, first, second]

variable {w : ℕ}

theorem addressRun_of_eval {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {c : Code} {result : ℕ}
    (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) (hc : c.protects 30 = true)
    (value : c.evalNat (readings pub) (readings m) (readings s) 48 = result) :
    AddressRun pub macros m s c result := by
  obtain ⟨es,t,run,cost,agree⟩ := c.runReadOnly pub macros m s safe
  exact ⟨es,t,run,cost,(congrFun agree 48).trans value,
    fun i hi => Fin.ext ((congrFun agree i).trans (c.evalNat_protected _ _ _ hc i hi)),run.execute⟩

/-- Native physical address computation returns the literal–exterior–pin layout address. -/
theorem physicalAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let field := frameField (readings pub) (readings m)
    AddressRun pub macros m s physicalAddress
      (physicalBitAddress (field 0) (field 1) (field 3) (field 4) (s 30).val (s 31).val) :=
  addressRun_of_eval safe (by decide) (physicalAddress_evalNat ..)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Every register below the protected boundary survives all conditional paths, including
paths with writes to shared memory. -/
theorem Code.fixedEval_protected (c : Code) (pub : Arg → ℕ) (z : NatState) {lo : ℕ}
    (hc : c.protects lo = true) (j : Reg) (hj : j.val < lo) :
    (c.fixedEval pub z).reg j = z.reg j := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha z ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.fixedEval]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | store => rfl
  | _ => exact Code.evalNat_protected _ pub z.mem z.reg hc j hj

theorem ofWords_update_mem {w : ℕ} (s : Bank w) (m : Memory w) (a : ℕ) (v : Word w) :
    NatState.ofWords s (Function.update m a v) =
      ⟨readings s, Function.update (readings m) a v.val⟩ := by
  apply congrArg (NatState.mk (readings s))
  funext i
  by_cases h : i = a <;> simp [readings, h]

/-- Every safe straight-line path of the natural evaluator executes at word width
`w` with the exact final register and memory readings. -/
theorem Code.runFixed {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : c.fixedSafe w (readings pub) (.ofWords s m)) :
    BoundedRun pub macros c s m c.slots (· = c.fixedEval (readings pub) (.ofWords s m)) := by
  induction c generalizing s m with
  | seq a b iha ihb =>
    obtain ⟨es,t,mt,ra,ha,he⟩ := iha s m safe.1
    obtain ⟨fs,u,mu,rb,hb,hf⟩ := ihb t mt (he ▸ safe.2)
    refine ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha hb),?_⟩
    simpa only [Code.fixedEval, ← he] using hf
  | ifLt x y a b iha ihb =>
    by_cases h : s x < s y
    · have h' : (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : ¬ (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | ifEq x y a b iha ihb =>
    by_cases h : s x = s y
    · have h' : (NatState.ofWords s m).reg x = (NatState.ofWords s m).reg y := congrArg Fin.val h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : (NatState.ofWords s m).reg x ≠ (NatState.ofWords s m).reg y := fun e => h (Fin.ext e)
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | store a v => exact ⟨_,_,_,Runs.store pub macros a v s m,le_rfl,ofWords_update_mem ..⟩
  | nop | constant | publicWord | copy | binary | load =>
    obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
    exact ⟨es,t,m,r,hc,congrArg (fun z => NatState.mk z (readings m)) he⟩
  | _ => exact safe.elim

/-- Sequencing bounded executions adds the two time allowances. -/
theorem BoundedRun.seq {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (first : BoundedRun pub macros a s m v P)
    (next : ∀ u mu, P (.ofWords u mu) → BoundedRun pub macros b u mu t Q) :
    BoundedRun pub macros (.seq a b) s m (v+t) Q := by
  obtain ⟨es,u,mu,r,hr,hp⟩ := first
  obtain ⟨fs,z,mz,r',hr',hq⟩ := next u mu hp
  exact ⟨_,z,mz,r.seq r',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hr'),hq⟩

/-- Weaken a postcondition or enlarge the allowed tick budget. -/
theorem BoundedRun.mono {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (run : BoundedRun pub macros c s m v P) (hb : v ≤ t) (hq : ∀ z, P z → Q z) :
    BoundedRun pub macros c s m t Q := by
  obtain ⟨es,u,mu,r,hc,hp⟩ := run
  exact ⟨es,u,mu,r,hc.trans hb,hq _ hp⟩

/-- A native counted loop consumes one guard tick per iteration and one final guard tick.
The supplied invariant includes the actual counter and bound registers at every stage. -/
theorem run_counted_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (x y : Reg) (body : Code) (N cost : ℕ) (P : ℕ → NatState → Prop)
    (regs : ∀ i z, P i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ s m, P i (.ofWords s m) → BoundedRun pub macros body s m cost (P (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hp : P i (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m ((N-i)*(cost+1)+1) (P N) := by
  obtain ⟨hx,hy⟩ := regs i _ hp
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hp ⊢
    exact ⟨_,s,m,Runs.whileDone (show ¬ (s x).val < (s y).val by omega),by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],hp⟩
  · have hlt : i < N := by omega
    obtain ⟨es,u,mu,r,hc,hq⟩ := step i hlt s m hp
    obtain ⟨fs,z,mz,r',hc',hp'⟩ := run_counted_loop pub macros x y body N cost P regs step
      (i+1) hlt u mu hq
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r r',?_,hp'⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    have he : N-i = (N-(i+1))+1 := by omega
    rw [he, Nat.add_mul, one_mul]
    omega
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAChecked
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Erase only rejecting checks in the arithmetic-fit test. The original
fragment still executes its rejection instructions. -/
def Code.relaxReject : Code → Code
  | .reject => .nop
  | .seq a b => .seq a.relaxReject b.relaxReject
  | .ifEq x y a b => .ifEq x y a.relaxReject b.relaxReject
  | .ifLt x y a b => .ifLt x y a.relaxReject b.relaxReject
  | c => c

/-- Erasing a guard leaves the register updates of the natural evaluator unchanged. -/
theorem Code.evalNat_relaxReject (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    c.relaxReject.evalNat pub mem s = c.evalNat pub mem s := by
  induction c generalizing s <;> simp_all [Code.relaxReject, Code.evalNat]

/-- Successful executions of a fitted read-only fragment pass its actual
rejecting guards. The registers at every later guard are the registers reached
by the earlier physical instructions. -/
theorem Runs.checked {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) (det : c.deterministic = true)
    (fit : c.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s)) :
    c.safeReadOnly w (readings pub) (readings m) (readings s) := by
  induction run with
  | @atom c s m a t sg bs atomic _ _ =>
    cases c <;> try contradiction
    all_goals exact fit
  | @seq a b s m es u mu fs t mt first second ih₁ ih₂ =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    have h₁ := ih₁ da fit.1
    obtain ⟨gs,z,rz,_,hz⟩ := a.runReadOnly pub macros m s h₁
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic da rz
    have h₂ := fit.2
    rw [Code.evalNat_relaxReject, ← hz] at h₂
    exact ⟨h₁,hz ▸ ih₂ db h₂⟩
  | @ifEq x y a b s m es t mt branch ih =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    by_cases h : s x = s y
    · have hn : readings s x = readings s y := congrArg Fin.val h
      simp only [h, ite_true] at ih
      simp only [Code.safeReadOnly, hn, ite_true]
      apply ih da
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_true] using fit
    · have hn : readings s x ≠ readings s y := fun e => h (Fin.ext e)
      simp only [h, ite_false] at ih
      simp only [Code.safeReadOnly, hn, ite_false]
      apply ih db
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_false] using fit
  | @ifLt x y a b s m es t mt branch ih =>
    obtain ⟨da,db⟩ := Bool.and_eq_true_iff.mp det
    by_cases h : s x < s y
    · have hn : readings s x < readings s y := h
      simp only [h, ite_true] at ih
      simp only [Code.safeReadOnly, hn, ite_true]
      apply ih da
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_true] using fit
    · have hn : ¬ readings s x < readings s y := h
      simp only [h, ite_false] at ih
      simp only [Code.safeReadOnly, hn, ite_false]
      apply ih db
      simpa only [Code.relaxReject, Code.safeReadOnly, hn, ite_false] using fit
  | choose | whileDone | whileStep => exact fit.elim

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAEdge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Scaled cable mean before choosing the current label. -/
def edgeBefore (z c other otherLabel otherBin width : ℕ) : ℕ :=
  if other < c then if otherLabel = otherBin then width*z else 0 else width

/-- Pinning the current endpoint multiplies a matching contribution by the label count. -/
def edgeAfter (z v ownBin before : ℕ) : ℕ := if v = ownBin then before*z else 0

/-- No choice, sign change, or call occurs in the edge contribution. -/
theorem edgeContrib_deterministic : edgeContrib.deterministic = true := rfl

/-- All registers outside the two outputs and three scratch words are preserved. -/
theorem edgeContrib_keeps (k : Reg) (h : k.val < 9 ∨ 13 < k.val) :
    edgeContrib.keeps k = true := by
  have ne (d : Reg) (lo : 9 ≤ d.val) (hi : d.val ≤ 13) : k ≠ d := by
    rintro rfl
    omega
  simp [edgeContrib, Code.block, bins, before, after, Code.keeps, ne 9 (by decide) (by decide),
    ne 10 (by decide) (by decide), ne 11 (by decide) (by decide), ne 12 (by decide) (by decide),
    ne 13 (by decide) (by decide)]

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

theorem bins_run (s : Bank w) :
    ∃ t, Runs pub macros bins s m (List.replicate 3 (tick w)) t m ∧
      t 12 = (if s 5 = s 11 then s 3 else s 4) ∧
      t 13 = (if s 5 = s 11 then s 4 else s 3) ∧
      ∀ k, k ≠ 12 → k ≠ 13 → t k = s k := by
  have branch (i j : Reg) (hj : j ≠ 12) :
      ∃ t, Runs pub macros (.seq (.copy 12 i) (.copy 13 j)) s m [tick w, tick w] t m ∧
        t 12 = s i ∧ t 13 = s j ∧ ∀ k, k ≠ 12 → k ≠ 13 → t k = s k := by
    let s' := Function.update s 12 (s i)
    have a : Runs pub macros (.copy 12 i) s m [tick w] s' m := Runs.localStep m rfl rfl
    have b : Runs pub macros (.copy 13 j) s' m [tick w] (Function.update s' 13 (s' j)) m :=
      Runs.localStep m rfl rfl
    exact ⟨_, a.seq b, by simp (config := {decide := true}) [s'], by simp [s',hj],
      fun k h₁ h₂ => by simp [s',h₁,h₂]⟩
  by_cases h : s 5 = s 11
  · obtain ⟨t,run,h₁,h₂,rest⟩ := branch 3 4 (by decide)
    exact ⟨t, Runs.ifEq (by simpa [h] using run), by simpa [h] using h₁,
      by simpa [h] using h₂, rest⟩
  · obtain ⟨t,run,h₁,h₂,rest⟩ := branch 4 3 (by decide)
    exact ⟨t, Runs.ifEq (by simpa [h] using run), by simpa [h] using h₁,
      by simpa [h] using h₂, rest⟩

theorem before_run (s : Bank w) :
    let b := if s 6 < s 1 then (if s 7 = s 13 then s 8 * s 0 else s 11) else s 8
    Runs pub macros before s m (List.replicate 3 (tick w)) (Function.update s 9 b) m := by
  dsimp only
  apply Runs.ifLt
  by_cases h : s 6 < s 1
  · simp only [h, ite_true]
    apply Runs.ifEq
    by_cases he : s 7 = s 13 <;> simp only [he, ite_true, ite_false] <;> exact Runs.localStep m rfl rfl
  · simp only [h, ite_false]
    have a : Runs pub macros (.copy 9 8) s m [tick w] (Function.update s 9 (s 8)) m :=
      Runs.localStep m rfl rfl
    have b : Runs pub macros .nop _ m [tick w] (Function.update s 9 (s 8)) m :=
      Runs.localStep m rfl rfl
    exact a.seq b

theorem after_run (s : Bank w) :
    let b := if s 2 = s 12 then s 9 * s 0 else s 11
    Runs pub macros after s m (List.replicate 2 (tick w)) (Function.update s 10 b) m := by
  dsimp only
  apply Runs.ifEq
  by_cases h : s 2 = s 12 <;> simp only [h, ite_true, ite_false] <;> exact Runs.localStep m rfl rfl

/-- Execute the oriented edge calculation on actual words. The scale bound ensures
that both multiplications agree with natural arithmetic. Every path takes nine
ordinary plus ticks and leaves shared memory untouched. -/
theorem edgeContrib_run (s : Bank w) (hz : 0 < (s 0).val)
    (fit : (s 8).val * (s 0).val^2 < 2^w) :
    let own := if (s 5).val = 0 then (s 3).val else (s 4).val
    let other := if (s 5).val = 0 then (s 4).val else (s 3).val
    let b := edgeBefore (s 0).val (s 1).val (s 6).val (s 7).val other (s 8).val
    ∃ t, Runs pub macros edgeContrib s m (List.replicate 9 (tick w)) t m ∧
      (t 9).val = b ∧ (t 10).val = edgeAfter (s 0).val (s 2).val own b ∧
      ∀ k : Reg, k.val < 9 ∨ 13 < k.val → t k = s k := by
  let s₀ := Function.update s 11 (0 : Word w)
  have r₀ : Runs pub macros (.constant 11 0) s m [tick w] s₀ m := Runs.localStep m rfl rfl
  obtain ⟨s₁,r₁,h₁₂,h₁₃,hrest⟩ := bins_run (pub := pub) (macros := macros) (m := m) s₀
  let b := if s₁ 6 < s₁ 1 then (if s₁ 7 = s₁ 13 then s₁ 8 * s₁ 0 else s₁ 11) else s₁ 8
  let s₂ := Function.update s₁ 9 b
  let a := if s₂ 2 = s₂ 12 then s₂ 9 * s₂ 0 else s₂ 11
  let s₃ := Function.update s₂ 10 a
  have run : Runs pub macros edgeContrib s m (List.replicate 9 (tick w)) s₃ m :=
    r₀.seq (r₁.seq ((before_run s₁).seq (after_run s₂)))
  have hr (k : Reg) (hk : k.val < 11) : s₁ k = s k := by
    have h₁ : k ≠ 11 := by rintro rfl; norm_num at hk
    have h₂ : k ≠ 12 := by rintro rfl; norm_num at hk
    have h₃ : k ≠ 13 := by rintro rfl; norm_num at hk
    simpa [s₀, h₁] using hrest k h₂ h₃
  have hzero : s₁ 11 = 0 := by simpa [s₀] using hrest 11 (by decide) (by decide)
  simp (config := {decide := true}) [s₀] at h₁₂ h₁₃
  have hmul : (s 8).val * (s 0).val < 2^w := by
    rw [pow_two, ← Nat.mul_assoc] at fit
    exact (Nat.le_mul_of_pos_right _ hz).trans_lt fit
  let own := if (s 5).val = 0 then (s 3).val else (s 4).val
  let other := if (s 5).val = 0 then (s 4).val else (s 3).val
  have orient : s 5 = 0 ↔ (s 5).val = 0 := Fin.ext_iff
  have hown : (s₁ 12).val = own := by simp only [h₁₂,apply_ite Fin.val, orient,own]
  have hother : (s₁ 13).val = other := by simp only [h₁₃,apply_ite Fin.val, orient,other]
  have hb : b.val = edgeBefore (s 0).val (s 1).val (s 6).val (s 7).val other (s 8).val := by
    simp only [b,hr 6 (by decide),hr 1 (by decide),hr 7 (by decide),hr 8 (by decide),
      hr 0 (by decide),hzero,apply_ite Fin.val,Fin.lt_def,Fin.ext_iff,Fin.val_mul,
      Nat.mod_eq_of_lt hmul,hother,edgeBefore,Fin.val_zero]
  have hb_le : b.val ≤ (s 8).val * (s 0).val := by
    rw [hb,edgeBefore]; split
    · split <;> omega
    · exact Nat.le_mul_of_pos_right _ hz
  have ha_fit : b.val * (s 0).val < 2^w := by
    rw [pow_two, ← Nat.mul_assoc] at fit
    exact (Nat.mul_le_mul_right _ hb_le).trans_lt fit
  rw [hb] at ha_fit
  refine ⟨s₃,run,?_,?_,fun k hk => run.keepsReg (edgeContrib_keeps k hk)⟩
  · change (s₃ 9).val = edgeBefore _ _ _ _ other _
    simpa (config := {decide := true}) [s₃,s₂] using hb
  · change (s₃ 10).val = edgeAfter _ _ own (edgeBefore _ _ _ _ other _)
    simp (disch := decide) only [s₃,s₂,a,Function.update_self,Function.update_of_ne,
      hr 2 (by decide),hr 0 (by decide),hzero,apply_ite Fin.val,Fin.ext_iff,Fin.val_mul,
      hown,Nat.mod_eq_of_lt ha_fit,hb,edgeAfter,Fin.val_zero]
end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISASelect
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w z : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {candidate : Code} {cost : ℕ} {f : Fin (z+1) → ℕ} {Ready : Bank w → Prop}

/-- The candidate fragment's required register and cost interface. Persistent
input registers, the label cursor, and the two incumbents survive each trial. -/
structure SelectionTrial (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (candidate : Code) (cost : ℕ) (f : Fin (z+1) → ℕ)
    (Ready : Bank w → Prop) : Prop where
  /-- The alphabet size and the constants used by the scan are present. -/
  values : ∀ s, Ready s → (s 0).val = z+1 ∧ (s 20).val = 1 ∧ (s 23).val = 0
  /-- Cursor and incumbent assignments preserve the candidate input invariant. -/
  write : ∀ s, Ready s → ∀ r : Reg, r = 2 ∨ r = 17 ∨ r = 18 →
    ∀ v, Ready (Function.update s r v)
  /-- Candidate evaluation preserves the registers owned by the minimizer. -/
  keeps : ∀ r : Reg, r = 2 ∨ r = 17 ∨ r = 18 → candidate.keeps r = true
  /-- A fitted trial returns the actual natural score in register 16. -/
  run : ∀ (i : Fin (z+1)) s, Ready s → (s 2).val = i.val →
    ∃ es t, Runs pub macros candidate s m es t m ∧ traceCost es ≤ cost ∧ Ready t ∧ (t 16).val = f i

def Best (f : Fin (z+1) → ℕ) (k : ℕ) (b : Fin (z+1)) : Prop :=
  b.val < k ∧ ∀ j : Fin (z+1), j.val < k → f b ≤ f j ∧ (f j ≤ f b → b ≤ j)

theorem best_next {i b : Fin (z+1)} (h : Best f i.val b) :
    Best f (i.val+1) (if f i < f b then i else b) := by
  obtain ⟨hb,hmin⟩ := h
  by_cases hlt : f i < f b
  · simp only [hlt,ite_true,Best]
    refine ⟨by omega,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j; exact ⟨le_rfl,fun _ => le_rfl⟩
    · have hne : j.val ≠ i.val := fun e => he (Fin.ext e)
      have h' := (hmin j (by omega)).1
      exact ⟨by omega,fun hj' => by omega⟩
  · simp only [hlt,ite_false,Best]
    refine ⟨by omega,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j; exact ⟨by omega,fun _ => Fin.le_def.mpr (by omega)⟩
    · have hne : j.val ≠ i.val := fun e => he (Fin.ext e)
      exact hmin j (by omega)

def saved (s : Bank w) : Bank w :=
  Function.update (Function.update s 17 (s 2)) 18 (s 16)

theorem save_run (s : Bank w) :
    Runs pub macros saveBest s m [tick w,tick w] (saved s) m := by
  let u := Function.update s 17 (s 2)
  have a : Runs pub macros (.copy 17 2) s m [tick w] u m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.copy 18 16) u m [tick w] (Function.update u 18 (u 16)) m :=
    Runs.localStep m rfl rfl
  simpa (config := {decide := true}) [u,saved,saveBest] using a.seq b

theorem saved_ready (ctx : SelectionTrial pub macros m candidate cost f Ready)
    {s : Bank w} (hr : Ready s) : Ready (saved s) :=
  ctx.write _ (ctx.write _ hr 17 (by simp) _) 18 (by simp) _

theorem compare_run (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) {b i : Fin (z+1)}
    (hb : (s 17).val = b.val) (hs : (s 18).val = f b)
    (hi : (s 2).val = i.val) (hf : (s 16).val = f i) :
    let b' := if f i < f b then i else b
    ∃ es t, Runs pub macros compareBest s m es t m ∧ traceCost es ≤ 3 ∧ Ready t ∧
      (t 17).val = b'.val ∧ (t 18).val = f b' ∧ t 2 = s 2 := by
  dsimp only
  by_cases h : f i < f b
  · have guard : s 16 < s 18 := Fin.lt_def.mpr (by simpa [hf,hs] using h)
    simp only [h,ite_true]
    refine ⟨_,saved s,Runs.ifLt (by simpa [guard] using save_run s),by rfl, saved_ready ctx hr,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) [saved,hi,hf]
  · have guard : ¬ s 16 < s 18 := fun he => h (by simpa [hf,hs] using Fin.lt_def.mp he)
    have no : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
    simp only [h,ite_false]
    exact ⟨_,s,Runs.ifLt (by simpa [guard] using no), by change 2 ≤ 3; decide, hr,hb,hs,rfl⟩

theorem select_loop (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) (hle : (s 2).val ≤ z+1) (b : Fin (z+1))
    (hb : (s 17).val = b.val) (hs : (s 18).val = f b) (best : Best f (s 2).val b) :
    ∃ es t, Runs pub macros (.whileLt 2 0 (selectBody candidate)) s m es t m ∧
      traceCost es ≤ (z+1-(s 2).val)*(cost+5)+1 ∧ Ready t ∧
      (t 17).val = (Cube.firstMinimum f).val ∧ (t 18).val = f (Cube.firstMinimum f) := by
  by_cases hlt : (s 2).val < z+1
  · let i : Fin (z+1) := ⟨_,hlt⟩
    have guard : s 2 < s 0 := Fin.lt_def.mpr ((ctx.values s hr).1.symm ▸ hlt)
    obtain ⟨es,u,ru,eu,hu,fu⟩ := ctx.run i s hr rfl
    have keep (r : Reg) (h : r = 2 ∨ r = 17 ∨ r = 18) : u r = s r :=
      ru.keepsReg (ctx.keeps r h)
    have hu₂ : (u 2).val = i.val := congrArg Fin.val (keep 2 (by simp))
    obtain ⟨fs,v,rv,ev,hv,bv,sv,hv₂⟩ := compare_run ctx u hu
      ((congrArg Fin.val (keep 17 (by simp))).trans hb)
      ((congrArg Fin.val (keep 18 (by simp))).trans hs) hu₂ fu
    let t := Function.update v 2 (v 2 + v 20)
    have rt : Runs pub macros (.binary .add 2 2 20) v m [tick w] t m := Runs.localStep m rfl rfl
    have ht : Ready t := ctx.write _ hv 2 (by simp) _
    have hfit : z+1 < 2^w := (ctx.values v hv).1 ▸ (v 0).isLt
    have hvval := (congrArg Fin.val hv₂).trans hu₂
    have ht₂ : (t 2).val = i.val+1 := by
      simp only [t,Function.update_self,Fin.val_add,(ctx.values v hv).2.1,hvval]
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    let b' := if f i < f b then i else b
    have ht₁₇ : (t 17).val = b'.val := by simpa (config := {decide := true}) [t,b'] using bv
    have ht₁₈ : (t 18).val = f b' := by simpa (config := {decide := true}) [t,b'] using sv
    obtain ⟨rest,out,rr,er,ho,bo,so⟩ := select_loop ctx t ht (by rw [ht₂]; exact i.isLt) b'
      ht₁₇ ht₁₈ (ht₂.symm ▸ best_next (i := i) best)
    refine ⟨_,out,Runs.whileStep guard (ru.seq (rv.seq rt)) rr,?_,ho,bo,so⟩
    change 1 + traceCost ((es ++ (fs ++ [tick w])) ++ rest) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append]
    have hdec : z+1-(s 2).val = (z+1-(t 2).val)+1 := by dsimp [i] at ht₂; omega
    rw [hdec,Nat.add_mul,one_mul]
    change 1+(traceCost es + (traceCost fs + 1) + traceCost rest) ≤ _
    omega
  · have he : (s 2).val = z+1 := by omega
    have guard : ¬ s 2 < s 0 := fun h => hlt ((ctx.values s hr).1 ▸ Fin.lt_def.mp h)
    have hfirst : Cube.firstMinimum f = b := (Cube.firstMinimum_eq_iff f b).mpr
      ⟨fun j => (best.2 j (he.symm ▸ j.isLt)).1,fun j => (best.2 j (he.symm ▸ j.isLt)).2⟩
    exact ⟨_,s,Runs.whileDone guard,by change 1 ≤ _; omega, hr,hfirst.symm ▸ hb,hfirst.symm ▸ hs⟩
termination_by z+1-(s 2).val
decreasing_by
  change z+1-(t 2).val < z+1-(s 2).val
  dsimp only [i] at ht₂
  rw [ht₂]
  omega

/-- A genuine native traversal of all candidates returns the mathematical least
minimizer, using one call to the scoring fragment per label. -/
theorem select_run (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) :
    ∃ es t, Runs pub macros (select candidate) s m es t m ∧
      traceCost es ≤ (z+1)*(cost+5)+4 ∧ Ready t ∧
      (t 17).val = (Cube.firstMinimum f).val ∧ (t 18).val = f (Cube.firstMinimum f) := by
  let u := Function.update s 2 (s 23)
  have ru : Runs pub macros (.copy 2 23) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu := ctx.write s hr 2 (by simp) (s 23)
  have hu₂ : (u 2).val = (0 : Fin (z+1)).val := by simpa [u] using (ctx.values s hr).2.2
  obtain ⟨es,v,rv,ev,hv,hf⟩ := ctx.run 0 u hu hu₂
  have hv₂ : (v 2).val = (0 : Fin (z+1)).val := (congrArg Fin.val (rv.keepsReg (ctx.keeps 2 (by simp)))).trans hu₂
  let a := saved v
  have ra := save_run (pub := pub) (macros := macros) (m := m) v
  have ha : Ready a := saved_ready ctx hv
  let t := Function.update a 2 (a 20)
  have rt : Runs pub macros (.copy 2 20) a m [tick w] t m := Runs.localStep m rfl rfl
  have ht : Ready t := ctx.write a ha 2 (by simp) _
  have ht₂ : (t 2).val = 1 := by simpa [t] using (ctx.values a ha).2.1
  have best : Best f (t 2).val 0 := by
    rw [ht₂]
    refine ⟨by simp,fun j hj => ?_⟩
    have hj₀ : j = 0 := Fin.ext (by simpa using (show j.val = 0 by omega))
    subst j
    exact ⟨le_rfl,fun _ => le_rfl⟩
  obtain ⟨rest,out,ro,er,ho,bo,so⟩ := select_loop ctx t ht (by omega) 0
    (by simpa (config := {decide := true}) [t,a,saved] using hv₂)
    (by simpa (config := {decide := true}) [t,a,saved] using hf) best
  refine ⟨_,out,ru.seq (rv.seq (ra.seq (rt.seq ro))),?_,ho,bo,so⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change 1 + (traceCost es + (2 + (1 + traceCost rest))) ≤ _
  rw [ht₂, Nat.add_sub_cancel] at er
  rw [Nat.add_mul,one_mul]
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPacketCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

def fixedPackets (i : Fin (n+1)) (s : Symbols d) :
    (((Fin n → Symbols d) × Bool) × Fin blocks) ≃ {p : Packet n d blocks // p.1.1 i = s} where
  toFun x := ⟨((i.insertNth (α := fun _ => Symbols d) s x.1.1, x.1.2),x.2), by simp⟩
  invFun p := ((i.removeNth p.val.1.1,p.val.1.2),p.val.2)
  left_inv x := by simp only [Fin.removeNth_insertNth]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact Fin.insertNth_eq_iff.mpr ⟨p.property.symm,rfl⟩

/-- The strict row contains exactly one packet for each combination of other
coordinate pairs, orientation and block. -/
theorem card_packets_row (i : Fin (n+1)) (s : Symbols d) :
    Fintype.card {p : Packet n d blocks // p.1.1 i = s} = 2*blocks*(d.choose 2)^n := by
  rw [← Fintype.card_congr (fixedPackets i s)]
  simp [card_symbols, Nat.mul_comm, Nat.mul_assoc]

/-- The exact selector prefix in each off-diagonal row; its length is independent
of the selected packet summands and the grouping coordinate. -/
theorem strict_rowSelectorBits (K h : ℕ) (i : Fin (n+1)) (s : Symbols d) :
    rowSelectorBits n d blocks K h i (Sym2.mk s.val.1 s.val.2) =
      2*blocks*(d.choose 2)^n * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  unfold rowSelectorBits
  simp_rw [packet_itemRow_eq_iff i s]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_packets_row]
  rfl

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPacketRank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

theorem rank_tail (t : Fin (packetTrials n d blocks)) :
    (finFunctionFinEquiv (fun j => finProdFinEquiv ((packetDigits n d blocks t).1.1 j))).val =
      t.val / blocks / 2 := by
  let code := (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1
  have he (j : Fin n) : finProdFinEquiv ((packetDigits n d blocks t).1.1 j) =
      finFunctionFinEquiv.symm code j := Equiv.apply_symm_apply ..
  rw [funext he, Equiv.apply_symm_apply]
  rfl

/-- Reading the index on a valid local trial produces the same global index
as directly reading the resulting physical packet. -/
theorem trialPacketIndex_eq (i : Fin (n+1)) (s : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val.val =
      packetIndex (packetRowEquiv i s t).val := by
  let x := packetDigits n d blocks t.val
  let p := (packetRowEquiv i s t).val
  have codes : (fun j => finProdFinEquiv (p.1.1 j).val) =
      i.insertNth (α := fun _ => Fin (d*d)) (finProdFinEquiv s.val)
        (fun j => finProdFinEquiv (x.1.1 j)) := by
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨by simp [p, packetRowEquiv], by ext j; simp [p, packetRowEquiv, Fin.removeNth, x]⟩
  have orientation : x.1.2.toNat = t.val.val / blocks % 2 := by
    rw [(packetDigits_values t.val).2.1]
    have hr := Nat.mod_lt (t.val.val / blocks) (by decide : 0 < 2)
    by_cases h : t.val.val / blocks % 2 = 1
    · simp [h]
    · simp [h]; omega
  change _ = ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    x.1.2.toNat) * blocks + x.2.val
  rw [codes, rank_insertNth, rank_tail, orientation, (packetDigits_values t.val).1]
  simp [trialPacketIndex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Every candidate address, including a rejected one, fits in the padded
global packet bank. Thus a single interval allocation covers the entire scan. -/
theorem trialPacketIndex_lt (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val <
      (d*d)^(n+1)*2*blocks := by
  let low := finProdFinEquiv.symm t
  let upper := finProdFinEquiv.symm low.1
  let full : Fin ((d*d)^(n+1)) := finFunctionFinEquiv (i.insertNth (α := fun _ => Fin (d*d))
    (finProdFinEquiv s.val) (finFunctionFinEquiv.symm upper.1))
  let addr := finProdFinEquiv (finProdFinEquiv (full, upper.2), low.2)
  have hf : full.val = insertDigit (d*d) ((d*d)^i.val) (s.val.1.val*d+s.val.2.val)
      (t.val/blocks/2) := by
    dsimp only [full]
    rw [rank_insertNth, Equiv.apply_symm_apply]
    change insertDigit _ _ (s.val.2.val + d*s.val.1.val) _ = _
    rw [show s.val.2.val + d*s.val.1.val = s.val.1.val*d+s.val.2.val by ring]
    rfl
  have eqn : addr.val = trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val := by
    change t.val%blocks + blocks*(t.val/blocks%2 + 2*full.val) = _
    rw [hf]
    unfold trialPacketIndex
    ring
  exact eqn ▸ addr.isLt

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPartnerLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Recover the actual branch of a register equality test. -/
theorem Runs.splitEq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {x y : Reg} {a b : Code} {s m es t mt} (r : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ fs, es = tick w :: fs ∧ Runs pub macros (if s x = s y then a else b) s m fs t mt := by
  cases r with
  | atom ha _ _ => cases ha
  | ifEq h => exact ⟨_,rfl,h⟩

variable {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {R u cost : ℕ} {Inv : Bank w → Prop} {ok : ℕ → Prop} {c : Code}

theorem increment_partner (ctx : PartnerRegs R u Inv) {s : Bank w} (hs : Inv s)
    (hlt : (s 11).val < R) :
    ∃ t, Runs pub macros (.binary .add 11 11 1) s m [tick w] t m ∧ Inv t ∧
      (t 11).val = (s 11).val + 1 := by
  let t := Function.update s 11 (PrivateRAM.BinaryOp.eval .add (s 11) (s 1))
  have hv := ctx.values s hs
  have hR : R < 2^w := hv.2.2 ▸ (s 3).isLt
  refine ⟨t,Runs.localStep m rfl rfl,ctx.counter s hs _,?_⟩
  simp only [t, Function.update_self, PrivateRAM.BinaryOp.eval, Fin.val_add, hv.1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every valid incident block gives a returning native loop with a linear per-partner budget. -/
theorem partnerLoop_complete (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    (good : ∀ i < R, i ≠ u → ok i) (s : Bank w) (hs : Inv s) (hle : (s 11).val ≤ R) :
    ∃ es t, Runs pub macros (partnerLoop c) s m es t m ∧
      traceCost es ≤ (R-(s 11).val)*(cost+4)+1 ∧ Inv t ∧ (t 11).val = R := by
  have hv := ctx.values s hs
  by_cases hlt : (s 11).val < R
  · have hlt' : s 11 < s 3 := show (s 11).val < (s 3).val by omega
    have branch : ∃ es t, Runs pub macros (.ifEq 11 2 .nop c) s m es t m ∧
        traceCost es ≤ cost+2 ∧ Inv t ∧ t 11 = s 11 := by
      by_cases he : s 11 = s 2
      · have hn : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
        refine ⟨_,s,Runs.ifEq (by simpa [he] using hn),?_,hs,rfl⟩
        change 2 ≤ cost+2
        omega
      · have hu : (s 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨es,t,r,hb,ht,hc⟩ := check.complete _ hlt hu s hs rfl (good _ hlt hu)
        refine ⟨_,t,Runs.ifEq (by simpa [he] using r),?_,ht,hc⟩
        change 1 + traceCost es ≤ cost+2
        omega
    obtain ⟨bs,v,b,hb,hv',hc⟩ := branch
    obtain ⟨z,r,hz,he⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx hv' (hc ▸ hlt)
    rw [hc] at he
    obtain ⟨fs,t,rr,hr,ht,ho⟩ := partnerLoop_complete ctx check good z hz (by omega)
    refine ⟨_,t,Runs.whileStep hlt' (b.seq r) rr,?_,ht,ho⟩
    change 1 + traceCost ((bs ++ [tick w]) ++ fs) ≤ _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    have hn : R-(s 11).val = R-(z 11).val+1 := by omega
    rw [hn,Nat.add_mul,one_mul]
    change 1 + (_ + 1 + _) ≤ _
    omega
  · exact ⟨_,s,Runs.whileDone (show ¬ (s 11).val < (s 3).val by omega),
      by change 1 ≤ _; omega,hs,by omega⟩
termination_by R-(s 11).val
decreasing_by have := congrArg Fin.val hc; omega

/-- At normal return every incident partner was checked, including the last one. -/
theorem partnerLoop_sound (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    {s : Bank w} (hs : Inv s) (start : (s 11).val = 0) {es t mt}
    (run : Runs pub macros (partnerLoop c) s m es t mt) :
    mt = m ∧ Inv t ∧ (t 11).val = R ∧ ∀ i < R, i ≠ u → ok i := by
  let Acc (z : Bank w) (mz : Memory w) := mz = m ∧ Inv z ∧ (z 11).val ≤ R ∧
    ∀ i < (z 11).val, i ≠ u → ok i
  have step : ∀ {z mz es z' mz'}, Acc z mz → z 11 < z 3 →
      Runs pub macros (.seq (.ifEq 11 2 .nop c) (.binary .add 11 11 1)) z mz es z' mz' →
      Acc z' mz' := by
    rintro z mz bs z' mz' ⟨hm,hi,hmax,hprev⟩ hlt body
    subst mz
    have hv := ctx.values z hi
    have hj : (z 11).val < R := hv.2.2 ▸ hlt
    obtain ⟨v,mv,a,b,_,r₁,r₂⟩ := Runs.seq_iff.mp body
    obtain ⟨fs,_,branch⟩ := r₁.splitEq
    have done : mv = m ∧ Inv v ∧ v 11 = z 11 ∧ ((z 11).val ≠ u → ok (z 11).val) := by
      by_cases he : z 11 = z 2
      · rw [ite_eq_left he] at branch
        have hn : Runs pub macros .nop z m [tick w] z m := Runs.localStep m rfl rfl
        obtain ⟨_,hv₁,hm₁⟩ := branch.unique_of_deterministic rfl hn
        subst v
        subst mv
        exact ⟨rfl,hi,rfl,fun h => (h ((congrArg Fin.val he).trans hv.2.1)).elim⟩
      · rw [ite_eq_right he] at branch
        have hu : (z 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨hm,ht,hc,hok⟩ := check.sound _ hj hu z hi rfl branch
        exact ⟨hm,ht,hc,fun _ => hok⟩
    obtain ⟨hmv,ht,hc,hok⟩ := done
    subst mv
    obtain ⟨v',inc,hv',hnext⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx ht (hc ▸ hj)
    obtain ⟨_,hz',hmz'⟩ := r₂.unique_of_deterministic rfl inc
    subst z'
    subst mz'
    rw [hc] at hnext
    refine ⟨rfl,hv',by omega,?_⟩
    intro i hil hu
    by_cases he : i = (z 11).val
    · subst i; exact hok hu
    · exact hprev i (by omega) hu
  obtain ⟨⟨hm,hv,hmax,all⟩,exit⟩ := run.while_invariant 11 3 _ Acc step rfl
    ⟨rfl,hs,by omega,by simp [start]⟩
  have hr := (ctx.values t hv).2.2
  have hn : (t 11).val = R := by change ¬ (t 11).val < (t 3).val at exit; omega
  exact ⟨hm,hv,hn,hn ▸ all⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexChains
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Contents of a linked list with all its nodes in the allocated prefix. -/
def Linked (m : ℕ → ℕ) (base bound ptr : ℕ) : List Incident → Prop
  | [] => ptr = 0
  | e :: es =>
    0 < ptr ∧ ptr ≤ bound ∧ m (nodeAddr base ptr+1) = e.dir ∧
      m (nodeAddr base ptr+2) = e.other ∧ m (nodeAddr base ptr+3) = e.width ∧
      Linked m base bound (m (nodeAddr base ptr)) es

/-- A prefix-bounded list is a valid input to the chooser's physical traversal. -/
theorem Linked.chain {m base bound ptr es} (h : Linked m base bound ptr es) :
    Chain m base ptr es := by
  induction es generalizing ptr with
  | nil => exact h ▸ Chain.nil
  | cons e es ih => exact .cons h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 (ih h.2.2.2.2.2)

/-- Agreement on all previously allocated node words preserves a list when the
allocated prefix grows. -/
theorem Linked.copy {m m' base bound bound' ptr es} (h : Linked m base bound ptr es)
    (grow : bound ≤ bound') (same : ∀ x, base ≤ x → x < base+4*bound → m' x = m x) :
    Linked m' base bound' ptr es := by
  induction es generalizing ptr with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨live,room,dir,other,width,tail⟩ := h
    have he : ∀ j ≤ 3, m' (nodeAddr base ptr+j) = m (nodeAddr base ptr+j) := by
      intro j hj; apply same <;> unfold nodeAddr <;> omega
    exact ⟨live,room.trans grow,(he 1 (by decide)).trans dir,(he 2 (by decide)).trans other,
      (he 3 (by decide)).trans width,by rw [show m' (nodeAddr base ptr) = _ from he 0 (by decide)]; exact ih tail⟩

/-- A node insertion touches only its four words and its cell's head. -/
theorem push_outside (m : ℕ → ℕ) (h b n c dir o w x : ℕ)
    (off : x ≠ h+c) (skip : x < b+n*4 ∨ b+n*4+3 < x) :
    push m h b n c dir o w x = m x := by
  simp only [push,Function.update_of_ne off,Function.update_of_ne (show x ≠ b+n*4+3 by omega),
    Function.update_of_ne (show x ≠ b+n*4+2 by omega),Function.update_of_ne (show x ≠ b+n*4+1 by omega),
    Function.update_of_ne (show x ≠ b+n*4 by omega)]

/-- Prepending one row extends exactly the appropriate cell list and leaves all
other lists intact. This accounts for the orientation and the one-based links. -/
theorem push_lists {m : ℕ → ℕ} {heads base n cells c : ℕ} (e : Incident)
    {lists : ℕ → List Incident} (old : ∀ k < cells, Linked m base n (m (heads+k)) (lists k))
    (sep : heads+cells ≤ base) (hc : c < cells) (k : ℕ) (hk : k < cells) :
    let m' := push m heads base n c e.dir e.other e.width
    Linked m' base (n+1) (m' (heads+k)) (if k = c then e :: lists k else lists k) := by
  intro m'
  have same : ∀ x, base ≤ x → x < base+4*n → m' x = m x := by
    intro x hx hy; apply push_outside <;> omega
  have prev := (old k hk).copy (Nat.le_succ n) same
  by_cases eq : k = c
  · subst k
    have hb : nodeAddr base (n+1) = base+n*4 := by simp [nodeAddr,Nat.mul_comm]
    have head : m' (heads+c) = n+1 := by simp [m',push]
    rw [ite_eq_left rfl,head]
    change 0 < n+1 ∧ n+1 ≤ n+1 ∧ _
    simp only [hb]
    refine ⟨Nat.zero_lt_succ _,le_rfl,?_,?_,?_,?_⟩
    all_goals simp [m',push,Function.update,
      show base+n*4 ≠ heads+c by omega,show base+n*4+1 ≠ heads+c by omega,
      show base+n*4+2 ≠ heads+c by omega,show base+n*4+3 ≠ heads+c by omega] at *
    exact prev
  · have off : m' (heads+k) = m (heads+k) := by apply push_outside <;> omega
    simpa only [ite_eq_right eq,off] using prev

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionStraight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed opcode slot count bounds the charged ticks of every successful loop-free,
burst-free path. -/
theorem Runs.cost_le_slots {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.unitCostPath = true) :
    traceCost es ≤ c.slots := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.unitCostPath] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih ih' =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    rw [Transmission.cost_append,Code.slots]
    exact Nat.add_le_add (ih h) (ih' j)
  | ifEq hr ih | ifLt hr ih | choose _ hr ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    have e := ih (by split <;> assumption)
    change 1 + _ ≤ 1 + _ + _
    unfold traceCost at e
    split at e <;> omega
  | whileDone | whileStep => contradiction

/-- Syntactic protection of the low registers, also allowing stores and binary choices. -/
def Code.preservesRange : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (16 < d.val)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b | .choose a b => a.preservesRange && b.preservesRange
  | .whileLt _ _ a => a.preservesRange
  | .call .. => false
  | _ => true

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Charge each successful iteration separately. In the public directory an unrelated
range has constant cost, even if its width is large. -/
theorem loop_runs {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (cursor bound : Reg) (body : Code) (hi : ℕ) (cost : ℕ → ℕ) (Inv : ℕ → Bank w → Memory w → Prop)
    (fields : ∀ i s m, Inv i s m → (s cursor).val = i ∧ (s bound).val = hi)
    (step : ∀ i < hi, ∀ s m, Inv i s m → ∃ es t mt, Runs pub macros body s m es t mt ∧
      Inv (i+1) t mt ∧ traceCost es ≤ cost i)
    (i : ℕ) (start : i ≤ hi) (s : Bank w) (m : Memory w) (init : Inv i s m) :
    ∃ es t mt, Runs pub macros (.whileLt cursor bound body) s m es t mt ∧
      Inv hi t mt ∧ traceCost es ≤ (∑ j ∈ Finset.Ico i hi, (cost j+1)) + 1 := by
  obtain ⟨hx,hy⟩ := fields i s m init
  by_cases he : i = hi
  · rw [he] at init ⊢
    exact ⟨_,s,m,.whileDone (show ¬ (s cursor).val < (s bound).val by omega),init,by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]⟩
  · have hlt : i < hi := by omega
    obtain ⟨es,t,mt,r,inv,hc⟩ := step i hlt s m init
    obtain ⟨fs,z,mz,rest,last,hc'⟩ := loop_runs cursor bound body hi cost Inv fields step (i+1) hlt t mt inv
    refine ⟨_,z,mz,.whileStep (show (s cursor).val < (s bound).val by omega) r rest,last,?_⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [cost_append, Finset.sum_eq_sum_Ico_succ_bot hlt]
    omega
termination_by hi-i

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderInstall

open VPVNP.BurstRAM

theorem atom_length {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt) (atomic : c.isAtom = true) :
    es.length = 1 := by
  cases run <;> first | rfl | cases atomic

theorem setup_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac widthSetup s m es t mt) : traceCost es = 6 := by
  rw [run.deterministic_cost (by decide)]
  simp only [widthSetup, Code.block, Runs.seq_iff] at run
  rcases run with ⟨_, _, _, _, rfl, r₁, _, _, _, _, rfl, r₂, _, _, _, _, rfl, r₃,
    _, _, _, fs, rfl, r₄, guard⟩
  have tail : fs.length = 2 := by
    cases guard with
    | atom h _ _ => cases h
    | ifLt branch =>
      split at branch <;> simp [atom_length branch rfl]
  simp [atom_length r₁ rfl, atom_length r₂ rfl, atom_length r₃ rfl, atom_length r₄ rfl, tail]

theorem step_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac widthStep s m es t mt) : traceCost es = 2 := by
  rw [run.deterministic_cost (by decide)]
  obtain ⟨_, _, _, _, rfl, halve, inc⟩ := Runs.seq_iff.mp run
  simp [atom_length halve rfl, atom_length inc rfl]

theorem half_clog {n : ℕ} (hn : 0 < n) :
    Nat.clog 2 (n + 1) = Nat.clog 2 (n / 2 + 1) + 1 := by
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n + 1)]
  congr 2
  omega

theorem width_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n k : ℕ) (s : Bank w) (m : Memory w)
    (hn : readings s 45 = n) (hk : readings s 46 = k)
    (hz : readings s 47 = 0) (ho : readings s 48 = 1) (ht : readings s 49 = 2)
    (fit : k + Nat.clog 2 (n + 1) < 2 ^ w) :
    ∃ es t, Runs pub macros (.whileLt 47 45 widthStep) s m es t m ∧
      traceCost es = 1 + 3 * Nat.clog 2 (n + 1) ∧
      readings t 46 = k + Nat.clog 2 (n + 1) := by
  by_cases pos : 0 < n
  · have halves := half_clog pos
    have inc : k + 1 < 2 ^ w := by omega
    have safe : widthStep.safeReadOnly w (readings pub) (readings m) (readings s) := by
      simp (config := {decide := true}) [widthStep, Code.safeReadOnly, Code.evalNat,
        addressOpFits, hk, ho, ht, inc]
    obtain ⟨es,t,r,_,eq⟩ := widthStep.runReadOnly pub macros m s safe
    have next (j : Reg) := congrFun eq j
    obtain ⟨fs,u,loop,cl,ret⟩ := width_loop pub macros (n / 2) (k + 1) t m
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, addressOp, hn, ht]
        using next 45)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, addressOp, hk, ho]
        using next 46)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, hz] using next 47)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, ho] using next 48)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, ht] using next 49)
      (by omega)
    have guard : s 47 < s 45 := show readings s 47 < readings s 45 by omega
    refine ⟨_,u,.whileStep guard r loop,?_,by omega⟩
    change 1 + traceCost (es ++ fs) = _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from
      VPVNP.RAMBuckets.cost_append ..]
    rw [step_cost r, cl, halves]
    omega
  · have zero : n = 0 := by omega
    have guard : ¬ s 47 < s 45 := show ¬ readings s 47 < readings s 45 by omega
    exact ⟨_,s,.whileDone guard,by change 1 = _; simp [zero],by simp [zero,hk]⟩
termination_by n
decreasing_by omega

theorem width_keeps (j : Reg) (hj : j.val < 45 ∨ 50 < j.val) : width.keeps j = true := by
  have ne (k : Reg) (h : 45 ≤ k.val ∧ k.val ≤ 50) : j ≠ k := by
    rintro rfl
    omega
  simp [width,widthSetup,widthStep,Code.block,Code.keeps,ne 45 (by decide),
    ne 46 (by decide),ne 47 (by decide),ne 48 (by decide),ne 49 (by decide)]

/-- The returned width and the exact trace cost of the deterministic calculation. -/
theorem width_exact {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 2 < 2 ^ w) :
    ∃ es t, Runs pub macros width s m es t m ∧
      traceCost es = 7 + 3 * Nat.clog 2 (readings s 45) ∧
      readings t 46 = Nat.clog 2 (readings s 45) := by
  let n := readings s 45
  have safe : widthSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [widthSetup, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOpFits]
    exact ⟨fun h => by simp [h] at hw, hw, fun h => h⟩
  obtain ⟨es,t,first,_,eq⟩ := widthSetup.runReadOnly pub macros m s safe
  have setup : readings t 45 = n - 1 ∧ readings t 46 = 0 ∧ readings t 47 = 0 ∧
      readings t 48 = 1 ∧ readings t 49 = 2 := by
    rw [eq]
    by_cases hp : 0 < readings s 45
    · simp (config := {decide := true}) [n,widthSetup,Code.block,Code.evalNat,addressOp,hp]
    · have z : readings s 45 = 0 := by omega
      simp (config := {decide := true}) [n,widthSetup,Code.block,Code.evalNat,z]
  obtain ⟨pred,zero,h47,h48,h49⟩ := setup
  have log : Nat.clog 2 ((n - 1) + 1) = Nat.clog 2 n := by cases n <;> simp
  have bound : Nat.clog 2 n ≤ w := Nat.clog_le_of_le_pow (s 45).isLt.le
  obtain ⟨fs,u,loop,cl,ret⟩ := width_loop pub macros (n - 1) 0 t m pred zero h47 h48 h49
    (by rw [log, Nat.zero_add]; exact bound.trans_lt Nat.lt_two_pow_self)
  refine ⟨_, u, first.seq loop, ?_, by simpa [log,n] using ret⟩
  change traceCost (es ++ fs) = 7 + 3 * Nat.clog 2 n
  rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from
    VPVNP.RAMBuckets.cost_append .., setup_cost first, cl, log]
  omega

/-- The fixed machine computes the ceiling binary logarithm within a linear
number of ticks in the resulting field width. Its memory and the caller's
registers outside the reserved scratch interval retain their exact readings. -/
theorem width_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 2 < 2 ^ w) :
    BoundedRun pub macros width s m (12 + 4 * Nat.clog 2 (readings s 45))
      (fun z => z.reg 46 = Nat.clog 2 (readings s 45) ∧ z.mem = readings m ∧
        ∀ j : Reg, (j.val < 45 ∨ 50 < j.val) → z.reg j = readings s j) := by
  obtain ⟨es,t,run,cost,ret⟩ := width_exact pub macros s m hw
  refine ⟨es, t, m, run, by omega, ret, rfl, ?_⟩
  intro j hj
  exact congrArg Fin.val (run.keepsReg (width_keeps j hj))

end RoutingISA.HeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- Read a rectangular array of processor rows at its row-major address. -/
theorem getElem?_rows {α : Type*} {N W : ℕ} (f : Fin N → List α)
    (hw : ∀ i, (f i).length = W) (i : Fin N) (j : ℕ) (hj : j < W) :
    (List.ofFn f).flatten[i.val * W + j]? = (f i)[j]? := by
  apply (RAMSort.getElem?_flatten_rect (rows := List.ofFn f) (W := W) ?_
    (by simp : i.val < (List.ofFn f).length) hj).trans
  · simp only [List.getElem_ofFn, Fin.eta]
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hw k

/-- A literal lookup reads the original program-prefix or free literal bit at its offset. -/
theorem header_literal (i : Fin L.processors) (j : Fin L.literal) :
    r.header[i.val*L.stride+j.val]? = (r.literal i)[j.val]? := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  rw [header, getElem?_rows r.row r.row_length i j hj]
  unfold row TeamTapeInput.inputData
  have lit : j.val < (r.literal i).length := by rw [r.literal_length]; exact j.isLt
  rw [List.append_assoc, List.getElem?_append_left lit]

/-- The time-zero memory reconstructed from the actual read/write records has the input segment. -/
theorem containsInput_initial (w : ℕ) :
    r.ContainsInput (RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)) :=
  fun _ h ↦ ite_eq_left h

/-- Booting a frame above the input segment preserves every actual processor bit. -/
theorem ContainsInput.boot {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (pub : Arg → Word w) (count : ℕ) (above : r.header.length ≤ (pub 0).val) :
    r.ContainsInput (bootMemory pub m count) := by
  intro a ha
  have lt : a < (pub 0).val := ha.trans_le above
  simpa [bootMemory, Nat.not_le.mpr lt] using h a ha

/-- A preserved literal probe returns the original bit of that processor's literal. -/
theorem ContainsInput.literal {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (i : Fin L.processors) (j : Fin L.literal) :
    m (i.val*L.stride+j.val) = TeamTapeInputEmit.headerWord w (r.literal i) j.val := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  have ha : i.val * L.stride + j.val < r.header.length := by
    rw [r.header_length]
    exact (Nat.add_lt_add_left hj _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right L.stride i.isLt)
  rw [h _ ha]
  simp only [TeamTapeInputEmit.headerWord, r.header_literal]

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedInterval
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Row-major directed pair address; the orientation is the cable's public source order. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.src m i)*l.alphabet + m (l.labels+l.dst m i)

/-- Total width of the live cables in one directed bin up to a given row. -/
def Layout.prefix (l : Layout) (m : ℕ → ℕ) (j k : ℕ) :=
  ∑ i ∈ Finset.range j, if l.src m i ≠ l.dst m i ∧ l.key m i = k then l.width m i else 0

/-- The stored ordinal is the prefix width of the cable's ordered pair, for a live cable. -/
def Layout.ordinal (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  if l.src m i = l.dst m i then 0 else l.prefix m i (l.key m i)

/-- Configuration words read by the native setup. -/
def Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop :=
  m (l.frame+6) = l.cables ∧ m (l.frame+7) = l.count ∧ m (l.frame+48) = l.labels ∧
    m (l.frame+56) = l.alphabet ∧ m (l.frame+57) = l.widths ∧ m (l.frame+58) = l.ordinals

/-- Register values reserved throughout the native scan. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => l.cables | 4 => l.count
  | 5 => l.labels | 6 => l.alphabet | 7 => l.widths | 8 => l.ordinals | 9 => l.alphabet^2 | _ => 0

/-- Ready configuration with all cable and scratch pointers loaded. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop := ∀ j : Reg, j.val ≤ 9 → z.reg j = l.regValue j.val

/-- A scratch-only instruction block retains the persistent setup registers. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 10 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Input addresses, scratch allocations, and total directed widths fit the native word. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Frame pointer addition and its largest field offset fit. -/
  frameFit : l.frame+58 < 2^w
  /-- Cable scanning counter fits. -/
  countFit : l.count < 2^w
  /-- Clearing the square table uses a word-sized limit. -/
  squareFit : l.alphabet^2 < 2^w
  /-- Each three-word cable interval is addressable. -/
  cableFit : l.cables + 3*l.count ≤ 2^w
  /-- Every label read is addressable and contains an in-range product-alphabet code. -/
  labelsFit : ∀ i < l.count, ∀ c ∈ [l.src m i, l.dst m i], l.labels+c < 2^w ∧ m (l.labels+c) < l.alphabet
  /-- Width output interval fits. -/
  widthsFit : l.widths + l.alphabet^2 ≤ 2^w
  /-- Ordinal output interval fits. -/
  ordinalsFit : l.ordinals+l.count ≤ 2^w
  /-- The two output intervals are disjoint. -/
  disjoint : ∀ k < l.alphabet^2, ∀ i < l.count, l.widths+k ≠ l.ordinals+i
  /-- Every processed row and label lookup avoids both output intervals. -/
  input : ∀ i < l.count, ∀ a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
    l.labels+l.src m i,l.labels+l.dst m i],
    (¬(l.widths ≤ a ∧ a < l.widths+l.alphabet^2)) ∧ (¬(l.ordinals ≤ a ∧ a < l.ordinals+l.count))
  /-- Cumulative bin widths do not overflow in the selected word size. -/
  volume : ∀ i ≤ l.count, ∀ k, l.prefix m i k < 2^w

/-- An exact prefix image of both output arrays, retaining all other memory. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (j : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Width after the first `j` descriptors. -/
  widths : ∀ k < l.alphabet^2, mem (l.widths+k) = l.prefix before j k
  /-- Ordinal of each completed descriptor. -/
  ordinals : ∀ i < j, mem (l.ordinals+i) = l.ordinal before i
  /-- Contents away from both output arrays. -/
  outside : ∀ x, ¬(l.widths ≤ x ∧ x < l.widths+l.alphabet^2) →
    ¬(l.ordinals ≤ x ∧ x < l.ordinals+l.count) → mem x = before x

/-- The directed ordered-pair index lies inside its square, even for matching labels. -/
theorem Layout.key_lt {l : Layout} {w : ℕ} {m : ℕ → ℕ} (h : l.Fits w m) {i : ℕ} (hi : i < l.count) :
    l.key m i < l.alphabet^2 := by
  have hs := (h.labelsFit i hi (l.src m i) (by simp)).2
  have hd := (h.labelsFit i hi (l.dst m i) (by simp)).2
  calc
    _ < (m (l.labels+l.src m i)+1)*l.alphabet := by dsimp [Layout.key]; rw [Nat.add_mul,one_mul]; omega
    _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two l.alphabet).symm

/-- Saving the start and advancing a bin count only for a live crossing. -/
def Layout.store (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if l.src before i = l.dst before i then Function.update mem (l.ordinals+i) 0 else
    let a := l.widths+l.key before i
    Function.update (Function.update mem (l.ordinals+i) (mem a)) a (mem a+l.width before i)

/-- Prefix and ordinal identities are preserved by both genuine native stores. -/
theorem Layout.Image.store {l : Layout} {w j : ℕ} {before mem : ℕ → ℕ} (h : l.Image before j mem)
    (fit : l.Fits w before) (hj : j < l.count) : l.Image before (j+1) (l.store before mem j) := by
  have hkey := l.key_lt fit hj
  constructor
  · intro k hk
    have sep := fit.disjoint k hk j hj
    by_cases hc : l.src before j = l.dst before j
    · simp [Layout.store,hc, Function.update_of_ne sep, h.widths k hk, Layout.prefix, Finset.sum_range_succ]
    · by_cases he : k = l.key before j
      · subst k
        simp [Layout.store,hc,h.widths _ hkey,Layout.prefix,Finset.sum_range_succ]
      · have ha : l.widths+k ≠ l.widths+l.key before j := by omega
        simp [Layout.store,hc,Function.update_of_ne ha,Function.update_of_ne sep,
          h.widths k hk,Layout.prefix,Finset.sum_range_succ,Ne.symm he]
  · intro i hi
    have sep := (fit.disjoint _ hkey i (by omega)).symm
    by_cases eq : i = j
    · subst i
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,Layout.ordinal,hc,Function.update_of_ne sep,h.widths _ hkey]
    · have ha : l.ordinals+i ≠ l.ordinals+j := by omega
      have hv := h.ordinals i (by omega)
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne sep,Function.update_of_ne ha,hv]
  · intro x hx hy
    have hxo : x ≠ l.ordinals+j := by intro he; apply hy; omega
    have hxw : x ≠ l.widths+l.key before j := by intro he; apply hx; omega
    by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne hxo,
      Function.update_of_ne hxw,h.outside x hx hy]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALengthCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM

/-- Layout read from the six words of the secondary header. -/
structure Layout where
  /-- Base of the row entries recomputed from the selectors. -/
  actual : ℕ
  /-- Base of the claimed row entries. -/
  claimed : ℕ
  /-- Number of row entries compared by this team. -/
  entries : ℕ
  /-- Base of the directional width totals. -/
  totals : ℕ
  /-- Number of coordinate directions. -/
  coordinates : ℕ
  /-- Raw decoded coordinate claim, prior to checking its range. -/
  chosen : ℕ

/-- Read the secondary header through the addressed primary frame. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let h := frameField pub mem 63
  ⟨mem (h+0), mem (h+1), mem (h+2), mem (h+3), mem (h+4), mem (h+5)⟩

/-- All physical header and array addresses used by the two scans fit the word width. -/
structure Fits (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Address of the primary pointer. -/
  primary : pub 0 + 63 < 2^w
  /-- Address of the last secondary word. -/
  header : frameField pub mem 63 + 5 < 2^w
  /-- Exclusive end of the computed row array. -/
  actual : (layout pub mem).actual + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the declaration array. -/
  claimed : (layout pub mem).claimed + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the column array. -/
  totals : (layout pub mem).totals + (layout pub mem).coordinates ≤ 2^w

/-- Registers loaded at the start of the row-equality scan. -/
def rowSetup : Code := .block [field 58 0, field 59 1, field 57 2,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- The claim is in range and the width at every earlier position is strictly larger. -/
def Least (l : Layout) (mem : ℕ → ℕ) : Prop :=
  l.chosen < l.coordinates ∧ ∀ j < l.coordinates,
    if j < l.chosen then mem (l.totals+l.chosen) < mem (l.totals+j)
    else mem (l.totals+l.chosen) ≤ mem (l.totals+j)

/-- The native comparison rule picks precisely the manuscript's first minimizer. -/
theorem least_iff_first {n : ℕ} (l : Layout) (mem : ℕ → ℕ)
    (size : l.coordinates = n+1) :
    Least l mem ↔ l.chosen = (Cube.firstMinimum (fun i : Fin (n+1) => mem (l.totals+i.val))).val := by
  let widths (i : Fin (n+1)) := mem (l.totals+i.val)
  constructor
  · rintro ⟨valid,checkWidth⟩
    let i : Fin (n+1) := ⟨l.chosen, size ▸ valid⟩
    have he : Cube.firstMinimum widths = i := (Cube.firstMinimum_eq_iff_scan widths i).mpr
      ⟨fun j hj => by simpa [widths,i,show j.val < l.chosen from hj] using checkWidth j (by rw [size]; exact j.isLt),
       fun j hj => by simpa [widths,i,show ¬ j.val < l.chosen from hj.not_gt] using checkWidth j (by rw [size]; exact j.isLt)⟩
    exact (congrArg Fin.val he).symm
  · intro he
    let i := Cube.firstMinimum widths
    have hi : l.chosen = i.val := he
    refine ⟨by rw [size,hi]; exact i.isLt, ?_⟩
    intro j hj
    let k : Fin (n+1) := ⟨j,size ▸ hj⟩
    obtain ⟨le,first⟩ := (Cube.firstMinimum_eq_iff widths i).mp rfl
    rw [hi]
    split
    · exact lt_of_not_ge fun bad => (show k < i from ‹j < i.val›).not_ge (first k bad)
    · exact le k

/-- Caller-visible data preserved by both scans. -/
def Kept (regs : Reg → ℕ) (mem : ℕ → ℕ) (z : NatState) : Prop :=
  z.mem = mem ∧ ∀ i : Reg, i.val < 56 → z.reg i = regs i

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- A range selected at the current team has safe arithmetic and passes all sender checks
in the sequence of true memories. An unselected range needs no payload checks. -/
def Ready (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (bits : ℕ → Bool) : Prop :=
  ∀ mode, role = some mode → ∀ j < (s 11).val, ∀ t, sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.permits pub t (rangeMemory mode pub s m bits j)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAOffsetLoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The single-partner instruction fragment returns the next prefix and cursor and
writes precisely the prefix at the current triple address. -/
def PartnerKernel {w : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) : Prop :=
  ∀ (u v j : ℕ), u < l.teams → v < l.teams → j < l.teams → ∀ (s : Bank w) (m : Memory w),
    l.ready (.ofWords s m) → (∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) →
    readings s 21 = u → readings s 22 = v → readings s 23 = j →
    readings s 20 = l.legPrefix row u v j →
    BoundedRun pub macros tabulatePartner s m tabulatePartner.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j+1 ∧
        z.reg 20 = l.legPrefix row u v (j+1) ∧
        z.mem = Function.update (readings m) (tripleIndex l.offsets l.teams u v j) (l.legPrefix row u v j))

variable {w : ℕ} {l : TableLayout} {row : ℕ → TableRow} {old : ℕ → ℕ}
  {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

def Inner (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v j : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j ∧ z.reg 20 = l.legPrefix row u v j ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams+j) (u*l.teams+v)

def Middle (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams) (u*l.teams+v)

def Outer (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ OffsetMemory l row old z.mem (u*l.teams*l.teams) (u*l.teams)

/-- Time allowance for processing one oriented pair of teams, including both loop resets. -/
def legCost (R : ℕ) := 1+(1+((R*(tabulatePartner.slots+1)+1)+legTail.slots))

def oneEndpoint : Code := .block [.copy 22 0, .whileLt 22 3 tabulateLeg, .binary .add 21 21 1]

/-- Tick allowance for completing all relays of one endpoint. -/
def endpointCost (R : ℕ) := 1+((R*(legCost R+1)+1)+1)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReady
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The destinations written in each active role fit and do not overlap the routing
frame, prefix table, or oriented-load table. Other regions need no allocation here. -/
def Range.scheduleSeparated (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      ∀ a, scheduleRead (readings pub) (readings m) teams a →
        a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open Physical RoutingISA.CubeLengths VPVNP.MotifBase

variable {n d blocks K h : ℕ}

/-- Every shared list is charged once to each of its two incident groups. -/
def incident (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) : ℕ :=
  ∑ p : Symbols d, if s = p.val.1 ∨ s = p.val.2 then reserved blocks K h D p else 0

/-- Total width of data descriptors arriving at one symbol group. -/
def dataAt {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (i : Fin (n+1)) (s : Fin d) : ℕ :=
  ∑ a, if recv a i = s then width a else 0

/-- The actual Section 8.2 joint group weights in native fixed-point units. -/
def groupWords {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (blocks K h b : ℕ) (D : LengthDeclaration n d) (j : ℕ) : ℕ :=
  if hj : j < d then TeamNative.scaledWeight (incident blocks K h D ⟨j,hj⟩)
    (dataAt recv width D.1 ⟨j,hj⟩) (groupRaw (blocks*(h*b)) D.1 ⟨j,hj⟩) else 0

/-- The shared writer's actual declaration inputs, including the closed selector prefix. -/
structure DeclarationFields (l : Layout) (mem : ℕ → ℕ) (blocks K h : ℕ) (D : LengthDeclaration n d) : Prop where
  /-- The shared group count equals the symbol alphabet size. -/
  groups : l.groups = d
  /-- All physical directions occur in each declared row. -/
  axes : l.axes = n+1
  /-- The grouping uses the declared coordinate word. -/
  axis : l.axis = D.1.val
  /-- The square array holds the declared unordered-pair widths. -/
  stored : StoredRows mem l.lengths D.2
  /-- Fixed-length selector prefix of each strict row. -/
  selectors : l.selectors =
    2*blocks*(d.choose 2)^n * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

/-- Target symbol and additive increment of one public row. -/
def Phase.target (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => i | .shared => i/l.groups | .data => l.symbol orig i

/-- Joint-weight increment for a declaration or incoming-cell descriptor. -/
def Phase.delta (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => 0
  | .shared => 1000000*l.rowCharge orig i (i/l.groups)
  | .data => 1000000*orig (l.demands+i)

/-- Store the initial raw charge or add the incident contribution to its actual symbol. -/
def Phase.step (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) :=
  let addr := l.weights + p.target l orig i
  Function.update mem addr (if p = .init then l.raw else mem addr+p.delta l orig i)

/-- Every target belongs to the actual alphabet. -/
theorem Phase.target_lt {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hd : 0 < l.groups)
    {i : ℕ} (hi : i < p.count l) : p.target l orig i < l.groups := by
  cases p with
  | init => exact hi
  | shared => exact (Nat.div_lt_iff_lt_mul hd).2 hi
  | data => exact Nat.mod_lt _ hd

theorem charge_target (p : Phase) (hp : p ≠ .init) (l : Layout)
    (orig : ℕ → ℕ) (i : ℕ) :
    p.value l orig (i+1) (p.target l orig i) =
      p.value l orig i (p.target l orig i) + p.delta l orig i := by
  cases p with
  | init => contradiction
  | shared =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.sharedTotal,
      Finset.sum_range_succ,Nat.mul_add]
    omega
  | data =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.dataTotal,
      Layout.dataCharge,Finset.sum_range_succ,Nat.mul_add]
    omega

/-- A total-word bound controls every intermediate additive update of the RAM pass. -/
theorem Image.incrementFits {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i w : ℕ}
    (h : Image p l orig mem i) (f : l.Fits w orig) (hp : p ≠ .init) (hi : i < p.count l) :
    mem (l.weights+p.target l orig i)+p.delta l orig i < 2^w := by
  have ht := p.target_lt (orig := orig) f.positive hi
  rw [h.weights _ ht, ← charge_target p hp]
  exact (value_le_weight p hp _ _ hi).trans_lt (f.weightsFit _ ht)

/-- A single concrete store moves the exact histogram image to its next prefix. -/
theorem Image.advance {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i : ℕ}
    (h : Image p l orig mem i) (hd : 0 < l.groups) (hi : i < p.count l) :
    Image p l orig (p.step l orig mem i) (i+1) := by
  have ht := p.target_lt (orig := orig) hd hi
  constructor
  · intro s hs
    by_cases he : s = p.target l orig i
    · subst s
      rw [Phase.step, Function.update_self]
      by_cases hp : p = .init
      · subst p
        simp [Phase.value,Phase.target]
      · rw [ite_eq_right hp, h.weights _ ht, ← charge_target p hp]
    · rw [Phase.step, Function.update_of_ne (show l.weights+s ≠ l.weights+p.target l orig i by omega),
        h.weights _ hs]
      cases p with
      | init =>
        change s ≠ i at he
        simp [Phase.value, show s < i+1 ↔ s < i by omega]
      | shared =>
        change s ≠ i/l.groups at he
        simp [Phase.value,Layout.sharedTotal,Finset.sum_range_succ,Layout.rowCharge,Ne.symm he]
      | data =>
        change s ≠ l.symbol orig i at he
        simp [Phase.value,Layout.dataTotal,Finset.sum_range_succ,Layout.dataCharge,Ne.symm he]
  · intro a ha
    rw [Phase.step,Function.update_of_ne (ha _ ht)]
    exact h.outside a ha

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSourceRegion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA

theorem live_offset (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (he : e < (d.liveRow lp t p f k).width) : (d.liveRow lp t p f k).offset + e < d.literal := by
  let a := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let s := slice a d.literal d.block k
  change e < s.2 at he
  obtain ⟨_,hi,_,_⟩ := (mem_slice_iff a d.literal d.block k (s.1+e)).mp
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left he _⟩
  change s.1+e < a+d.literal at hi
  change s.1-a+e < d.literal
  have h : a ≤ s.1 := le_max_left ..
  omega

/-- Compaction can remove empty slices, but every represented bit refers to a true
processor and to a fitted lane of its source field. -/
theorem Layout.populated_source_bounds (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width) :
    r.processor < d.processors ∧ r.offset+e < d.literal := by
  obtain ⟨i,_,rfl,_⟩ := (d.mem_directory_iff pp lp r).mp hr
  by_cases part : i < 2*d.entries <;> simp only [row,part,ite_true,ite_false] at he ⊢
  · exact ⟨Nat.mod_lt _ hp,(tail_field_bounds d pp _ _ _ he).2⟩
  · exact ⟨Nat.mod_lt _ hp,live_offset d lp _ _ _ _ _ he⟩

/-- Source-address protection requires just the ends of the processor input and
substitution arrays, uniformly in all populated data rows. -/
theorem Layout.source_below (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width)
    (L : Pins.Layout) (processors : d.processors = L.processors) (literal : d.literal = L.literal)
    (origin : ℕ) (input : L.processors*L.stride ≤ origin) (substitute : L.ibase+L.count ≤ origin) :
    r.sourceBase L + e < origin := by
  obtain ⟨pproc,off⟩ := d.populated_source_bounds pp lp hr hp he
  rw [processors] at pproc
  rw [literal] at off
  by_cases fld : r.field = 0
  · simpa [Row.sourceBase,fld,Nat.add_assoc] using (literal_address_lt L pproc off).trans_le input
  · have h : r.processor*L.literal+(r.offset+e) < L.count :=
      (Nat.add_lt_add_left off _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.literal pproc)
    simpa [Row.sourceBase,fld,Nat.add_assoc] using (Nat.add_lt_add_left h L.ibase).trans_le substitute

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionImageDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {l : TableLayout} {row : ℕ → TableRow} {w : ℕ} {before : ℕ → ℕ} {m : Memory w}

/-- Each local destination interval fits a machine word and excludes the descriptor
and ordinal arrays. A pure sender has no destination to check. -/
def Range.directorySeparated (r : Range w) (self : Word w) (l : TableLayout) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧ ∀ a, l.contains .records a ∨ l.contains .ordinals a →
      a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamRowDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Chronological private bits from this team's roles alone. -/
def choices (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (bits : ℕ → List Bool) :=
  (List.range (l.d*l.d)).flatMap fun q => if owner (q/l.d) = l.teamID then bits q else []

/-- Constant classification work at every ordered pair, with local work charged only
to the group that the physical owner table assigns to this team. -/
def ticks (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) :=
  TeamRowPrepare.setup.slots + (∑ q ∈ Finset.range (l.d*l.d),
    (TeamRowPrepare.prepare.slots+5 + if owner (q/l.d) = l.teamID then cost q else 0)) + 1

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)
open Packing.Directory.ISA (encodeRows encodeRows_length)

variable {w : ℕ}

theorem row_words (r : Row) : r.words.length = 7 := rfl

theorem encodeRows_at (rows : List Row) (i : Fin rows.length) (j : Fin 7) :
    (encodeRows w rows)[i.val*7+j.val]? = some (word w ((rows[i.val]).words[j.val]'j.isLt)) := by
  induction rows with
  | nil => exact i.elim0
  | cons r rows ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,encodeRows,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem?_eq_getElem (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem_map]
    · change (r.words.map (word w) ++ encodeRows w rows)[(k.val+1)*7+j.val]? = some _
      have atEnd : (r.words.map (word w)).length ≤ (k.val+1)*7+j.val := by rw [List.length_map,row_words]; omega
      rw [List.getElem?_append_right atEnd,List.length_map,row_words,
        show (k.val+1)*7+j.val-7 = k.val*7+j.val by omega]
      exact ih k

/-- A read from the true input published by the placement generator recovers the
seven original natural fields, at their true compacted row number. -/
theorem DataWriter.demandAt_published (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) (i : Fin rows.length)
    (fitted : ∀ x ∈ rows[i.val].words, x < 2^w) :
    demandAt (readings (Packing.Directory.ISA.publish m frame base rows)) (base+i.val*7) = rows[i.val] := by
  obtain ⟨_,read⟩ := Packing.Directory.ISA.publish_read m frame base rows before
  have atWord (j : Fin 7) : readings (Packing.Directory.ISA.publish m frame base rows)
      (base+i.val*7+j.val) = (rows[i.val]).words[j.val]'j.isLt := by
    have room : i.val*7+j.val < (encodeRows w rows).length := by rw [encodeRows_length]; have := i.isLt; have := j.isLt; omega
    have eq := encodeRows_at (w := w) rows i j
    rw [List.getElem?_eq_getElem room] at eq
    have h := read ⟨i.val*7+j.val,room⟩
    change (Packing.Directory.ISA.publish m frame base rows (base+i.val*7+j.val)).val = _
    rw [Nat.add_assoc, h]
    change ((encodeRows w rows)[i.val*7+j.val]'room).val = _
    exact (congrArg Fin.val (Option.some.inj eq)).trans (word_val _ _ (fitted _ (List.getElem_mem j.isLt)))
  exact congrArg₇_row (atWord 0) (atWord 1) (atWord 2) (atWord 3) (atWord 4) (atWord 5) (atWord 6)
where
  congrArg₇_row {a b c d e f g a' b' c' d' e' f' g' : ℕ}
      (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f') (hg : g = g') :
      Row.mk a b c d e f g = Row.mk a' b' c' d' e' f' g' := by subst_vars; rfl

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedSingleRowModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

/-- A row of singleton trials fixes one ordered symbol pair and visits all remaining label digits.
Each pair that shares a coordinate has its own interval of singleton bits. -/
structure SingleRowData (n d len : ℕ) where
  /-- Coordinate at which the two symbols are fixed. -/
  axis : Fin (n+1)
  /-- Source symbol at the grouping coordinate. -/
  left : Fin d
  /-- Destination symbol at the grouping coordinate. -/
  right : Fin d
  /-- Absolute start of the global singleton reservation. -/
  bank : ℕ
  /-- Next selector address at entry. Singleton visits leave this cursor in place. -/
  selector : ℕ
  /-- Next address in the shared crossing stream at entry. -/
  crossing : ℕ
  /-- Prescribed bits at actual ordered endpoint labels. -/
  value : Label (n+1) d × Label (n+1) d → Fin len → Bool

namespace SingleRowData

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- A candidate is active precisely when the reconstructed endpoint labels share a coordinate. -/
abbrev selected (t : Fin (singlePairTrials n d)) := singleTrialValid D.axis D.left D.right t

/-- Actual endpoint labels of a candidate. -/
def pair (t : Fin (singlePairTrials n d)) : Label (n+1) d × Label (n+1) d :=
  (singleOrderedPairs D.axis D.left D.right t).val

/-- Consecutive bits at one endpoint pair, in the native ordinal order. -/
def bits (t : Fin (singlePairTrials n d)) := List.ofFn (D.value (D.pair t))

/-- Source mode of each singleton slot is determined by group equality. -/
def positions (t : Fin (singlePairTrials n d)) :=
  singlePositions (decide (D.left = D.right)) (D.bits t)

end SingleRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterAssignmentViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Physical Physical.VertexIndex Tally VPVNP.BurstRAM VPVNP.MotifBase

variable {n d blocks b h K s : ℕ} {Team : Type*} {u : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The owner-side demand lookup reads the unique private bit assigned to that end. -/
def demands (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Ends n) (j : Fin (h*b)) : Bool :=
  lookup bits (.inr (.inl (p,e,j)))

/-- The supply lookup reads the single common bit for a cut edge and the unique
private bit of its tail's team for each other edge. -/
def supplies (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (j : Fin (payload (onEdge s) (u p).2 e)) : Bool := lookup bits (.inr (.inr ⟨p,e,j⟩))

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISASingleTallyRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM Finset

/-- The candidate overhead is paid once per compressed label pair, while the
bit loop is entered only for singleton pairs at the specified orientation. -/
def rowCost {n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (bits : ℕ) : ℕ :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 +
    if singleTrialValid i a b t then 5+bits*(13*(n+1)+7) else 1)) + 1

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterVisits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Owned
open scoped BigOperators

variable {n d : ℕ}

/-- The packet stream emitted by the ascending counter for this strict row. -/
def packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) : List (Packet n d blocks) :=
  (List.finRange (packetTrials n d blocks)).filterMap (packetTrial i s)

/-- The two nested ascending native loops for one orientation of a singleton row. -/
def singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) : List (SingleSlot n d blocks width) :=
  (List.finRange (singlePairTrials n d)).flatMap fun t =>
    (List.finRange (blocks*width)).filterMap (singleTrial i a b t)

/-- The counter obtained from the packet's remaining symbol pairs, orientation and block. -/
def packetOrdinal {blocks : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) : Fin (packetTrials n d blocks) :=
  (packetDigits n d blocks).symm (((fun j => (p.1.1 (i.succAbove j)).val),p.1.2),p.2)

/-- The pair counter reconstructed by removing the grouping coordinate from the two labels. -/
def singleCounter {blocks width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) : Fin (singlePairTrials n d) :=
  (singleOtherLabels n d).symm (i.removeNth z.1.val.1,i.removeNth z.1.val.2)

theorem packet_hit {blocks : ℕ} (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks))
    (p : Packet n d blocks) (h : packetTrial i s t = some p) : p.1.1 i = s ∧ packetOrdinal i p = t := by
  unfold packetTrial at h
  split at h
  · rename_i ht
    cases Option.some.inj h
    exact ⟨(packetRowEquiv i s ⟨t,ht⟩).property,congrArg Subtype.val ((packetRowEquiv i s).symm_apply_apply ⟨t,ht⟩)⟩
  · contradiction

theorem single_hit {blocks width : ℕ} (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (j : Fin (blocks*width)) (z : SingleSlot n d blocks width) (h : singleTrial i a b t j = some z) :
    (z.1.val.1 i = a ∧ z.1.val.2 i = b) ∧ singleCounter i z = t ∧ z.2 = j := by
  obtain ⟨hx,hj⟩ := (singleTrial_some_iff i a b t j z).mp h
  have hs := (singleOrderedPairs i a b t).property
  rw [hx] at hs
  refine ⟨hs,?_,hj.symm⟩
  change (singleOrderedPairs i a b).symm ⟨z.1.val,hs⟩ = t
  rw [← (show singleOrderedPairs i a b t = ⟨z.1.val,hs⟩ from Subtype.ext hx), Equiv.symm_apply_apply]

/-- A packet is emitted exactly on the strict row of its grouping symbols. -/
theorem mem_packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) (p : Packet n d blocks) :
    p ∈ packetVisits blocks i s ↔ p.1.1 i = s := by
  simp only [packetVisits,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,ht⟩; exact (packet_hit i s t p ht).1
  · intro hp
    exact ((packetTrial_exactly_once (width := 0) i s p).mpr ((packet_itemRow_eq_iff i s p).mpr hp)).exists

/-- The ordered singleton scan emits precisely the slots with its designated source and destination symbols. -/
theorem mem_singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ↔ z.1.val.1 i = a ∧ z.1.val.2 i = b := by
  simp only [singleVisits,List.mem_flatMap,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,j,h⟩; exact (single_hit i a b t j z h).1
  · intro hz
    let x := (singleOrderedEquiv blocks width i a b).symm ⟨z,hz⟩
    have hx : singleOrderedEquiv blocks width i a b x = ⟨z,hz⟩ := Equiv.apply_symm_apply ..
    exact ⟨x.1.val,x.2,by simp only [singleTrial,dite_eq_left x.1.property,hx]⟩

/-- The two orientations taken together emit exactly the singletons of the unordered row. -/
theorem mem_singleVisits_append (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ++ singleVisits blocks width i b a ↔
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b := by
  rw [List.mem_append,mem_singleVisits,mem_singleVisits]
  exact Sym2.eq_iff.symm

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {pc reg k routines R r w a d : ℕ}

/-- The whole free suffix on the true literal, in its original order. -/
theorem literal_splitWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∃ pref : List Bool, pref.length = freeStartWith physical r k reg w n ∧ F.literal j = pref ++ List.ofFn (S.free u j) := by
  intro G F
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let control := sitePrefix (S.publicWords u) S.block S.limit S.burst (S.start P u) j e n
  let first := programPrefix physical ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let cap := prefixCapacity r k reg w n
  refine ⟨first ++ control ++ List.replicate (cap-control.length) false ++ [S.advice u j],?_,?_⟩
  · have hc : control.length ≤ cap := sitePrefix_length_le ..
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,first,
      TeamTapeInput.length_parameters,length_setupBits,freeStartWith,FiniteBoot.offset,entryLiteral]
    dsimp only [cap] at *
    unfold cutWidth
    omega
  · change programPrefix physical ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,control,cap,payload,List.append_assoc]

/-- Read a supplied free bit on the same raw input that reaches the field
accumulator and its native row checker. -/
theorem literal_free_getWith (physical : Program) (P : TeamOpcode.Program pc reg k routines)
    (S : SiteData R r reg k w a) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ibase hbase starbase : ℕ) (z : Fin a) :
    let G := wiringWith physical P S d link n e fit
    ((G.processorFields u pin ext ibase hbase starbase).literal j)[freeStartWith physical r k reg w n+z.val]? =
      some (S.free u j z) := by
  intro G
  obtain ⟨pref,hl,eq⟩ := literal_splitWith physical P S link n e fit u j pin ext ibase hbase starbase
  rw [eq,←hl,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  simp

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPacketWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA

variable {w d : ℕ}

theorem word_window {w : ℕ} (mem : Memory w) (base : ℕ)
    (before after : List Bool) (xs : List (List Bool))
    (bits : ∀ j < (before ++ xs.flatten ++ after).length, (mem (base+j)).val =
      ((before ++ xs.flatten ++ after)[j]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem (base+before.length) xs := by
  apply DiagonalResidueRAM.wordsAt_of_flat
  intro j
  have hj := j.isLt
  have mid : before.length+j.val < (before ++ xs.flatten).length := by
    simp only [List.length_append]
    omega
  have lt : before.length+j.val < (before ++ xs.flatten ++ after).length := by
    simp only [List.length_append] at mid ⊢
    omega
  have h := bits _ lt
  rw [List.getElem?_append_left mid, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj, Option.getD_some, ← Nat.add_assoc] at h
  exact h

/-- The contiguous literal packet supplies the exact two decoded word banks and
the trailing reference index, all at their native addresses. -/
theorem ReferencePacket.word_banks (packet : ReferencePacket w d) (mem : Memory w) (dense : ℕ)
    (bitAt : ∀ i < packet.bits.length, (mem (dense+i)).val = (packet.bits[i]?.getD false).toNat) :
    DiagonalTallyBits.WordsAt mem dense (packet.entry.map wordBits) ∧
      DiagonalTallyBits.WordsAt mem (dense+packet.entry.length*w) ((List.ofFn packet.extension).map wordBits) ∧
      ∀ i : Fin d, (mem (dense+packet.offset+i.val)).val = (packet.reference i).toNat := by
  let front := (packet.entry.map wordBits).flatten
  let extension := (List.ofFn packet.extension).map wordBits
  have hfront : front.length = packet.entry.length*w := by
    change (packet.entry.flatMap wordBits).length = _
    simp [List.length_flatMap]
  have split : packet.bits = front ++ extension.flatten ++ List.ofFn packet.reference := by
    simp [ReferencePacket.bits,front,extension,List.flatMap_def]
  constructor
  · have h := word_window mem dense [] (extension.flatten ++ List.ofFn packet.reference) (packet.entry.map wordBits)
    apply (Nat.add_zero dense) ▸ h
    change ∀ i < ([] ++ front ++ (extension.flatten ++ List.ofFn packet.reference)).length, _
    simpa only [List.nil_append,List.append_assoc,split] using bitAt
  constructor
  · rw [← hfront]
    apply word_window mem dense front (List.ofFn packet.reference) extension
    simpa only [split] using bitAt
  · intro i
    have hi : packet.offset+i.val < packet.bits.length := by rw [packet.bits_length]; omega
    have h := bitAt _ hi
    simpa only [packet.reference_at i,Option.getD_some,Nat.add_assoc] using h

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPacketRowModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

/-- The physical packet produced at a selected finite trial. -/
abbrev packet (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t) :=
  (packetRowEquiv D.axis D.pair ⟨t,ok⟩).val

/-- The body rectangle prepared for the actual owned side of this packet. -/
def body (p : Packet n d blocks) :=
  bodyPositions (D.select p) D.axis (ownerBit D.axis p.1.2 D.high) (D.demand p) (D.supply p)

/-- The actual crossing length of this selected packet in the chosen cut. -/
def crossLength (p : Packet n d blocks) :=
  ∑ v : Vertex (n+1), payload (onEdge s) (D.select p).2 (v,D.axis)

/-- Private choices at a candidate: the body word at a selected physical packet and the empty
sequence on an invalid trial. -/
def choices (t : Fin (packetTrials n d blocks)) :=
  if ok : packetTrialValid t then ((D.body (D.packet t ok)).map Position.digit).flatMap Digit.choices else []

end PacketRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeConstants
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Tally
open DiagonalTallyPacketEmit

variable {n b h K s : ℕ}

/-- Consecutive disjoint placement after all primary frame words. -/
structure Fits (f : Frame) (w base idBase : ℕ) (id : TableEntry n b h K s → ℕ) : Prop where
  /-- The immutable frame precedes both literal words. -/
  frame : base+112 ≤ f.zeroAddr
  /-- Separate Boolean constants. -/
  zero : f.zeroAddr < f.oneAddr
  /-- Recipes begin after the literal one. -/
  one : f.oneAddr < f.recipes
  /-- Table numbers begin after the fixed recipes. -/
  recipesRoom : f.recipes+(recipes n b h K s).length ≤ idBase
  /-- Last cursor fits. -/
  idsRoom : idBase+(ids id).length < 2^w
  /-- Each fixed recipe code is representable at this word width. -/
  recipeWords : ∀ x ∈ recipes n b h K s, x < 2^w
  /-- Each fixed scalar position number is representable. -/
  idWords : ∀ x ∈ ids id, x < 2^w

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeConstantRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

end RoutingISA.Constants

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM Cube Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Four real frame pointers designate the fixed lookup constants. -/
def Fields (f : Frame) (base idBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  mem (base+81)=f.zeroAddr ∧ mem (base+82)=f.oneAddr ∧ mem (base+79)=f.recipes ∧ mem (base+47)=idBase

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeConstantArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Preserve the dynamic descriptors and triples and set the fixed operands
to the actual chosen contiguous ranges. -/
noncomputable def inArena (f : Frame) (fresh n b h K s : ℕ) : Frame :=
  { f with
    zeroAddr := fresh
    oneAddr := fresh+1
    recipes := fresh+2
    width := argumentWidth n b h K s
    vertices := Fintype.card (Vertex (n+1)) }

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamPrivateKeysPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.VertexIndex Tally VPVNP.MotifBase

open scoped Classical

variable {n d blocks h K : ℕ}

/-- Decode the private key of a physical body slot, skipping unused lanes,
crossing supplies and slots assigned to the opposite symbol group. -/
def packetPrivateKey (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : BodySlot n b h s → Option (Assignment.BitIndex b s select)
  | .inl (e,j) =>
    if cornerBits p (Assignment.endVertex e) i = high then some (.inr (.inl (p,e,j))) else none
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) (select p).2 e then
      if e.2 ≠ i ∧ cornerBits p e.1 i = high then some (.inr (.inr ⟨p,e,⟨j.val,hj⟩⟩)) else none
    else none

/-- Ordered keys for one high or low packet view in the actual physical body traversal. -/
def packetPrivateKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (List.finRange (bodyWidth n b h s)).filterMap fun j =>
    packetPrivateKey b s select i p high ((bodyOrder n b h s).symm j)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamScatterRowClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

/-- Exact packet-row tick allowance from `PacketRowData.scatterRow_run`. -/
def packetTicks (n d blocks b h K s : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 +
    if packetTrialValid t then Scatter.ownedPacketCost n b h K s else 1)) + 1

/-- Exact ordered singleton-row tick allowance from `SingleRowData.scatterRow_run`. -/
def singleTicks (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 + if singleTrialValid i u v t then
    Scatter.startSingle.slots+5*(blocks*width)+2 else 1)) + 1

/-- One owned role in an unordered row. A strict row scatters its packet
sides and both orientations of its singleton intervals. -/
def scatterRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then singleTicks blocks (h*b) i u v else
    packetTicks n d blocks b h K s + singleTicks blocks (h*b) i u v + singleTicks blocks (h*b) i v u

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAHeaderInstallExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM DiagonalResidueRAM TeamContraction.JointHeader
open TeamContraction.ProcessorSlots

/-- All other extension slots, including the power table and placement arrays,
retain the values supplied by the caller. -/
theorem pinFields_other {w : ℕ} (old : Fin 81 → Word w) (header d a bc blocks profile cap : ℕ)
    (j : Fin 81) (outside : j.val+31 ∉ [59,60,61,63,109,110,111]) :
    pinFields old header d a bc blocks profile cap j = old j := by
  have h : operand header d a bc blocks profile cap (j.val+31) = none := by
    unfold operand
    split <;> simp_all
  simp [pinFields,h]

/-- Any resident copy of the chosen joint extension supplies the prescribed cube scalars. -/
theorem resident_operand_at {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    {field value : ℕ}
    (installed : ∀ j : Fin 81, 31+j.val=field → m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value := by
  have hfield : field ∈ [59,60,61,63,109,110,111] := by
    unfold operand at chosen
    split at chosen <;> simp_all
  have fieldBounds : 31 ≤ field ∧ field ≤ 111 := by simp at hfield; omega
  let j : Fin 81 := ⟨field-31,by omega⟩
  have e : j.val+31 = field := by dsimp [j]; omega
  have hgeo : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := by
    simp [e] at hfield ⊢
    omega
  have raw := installed j (by omega)
  unfold jointFields at raw
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j hgeo] at raw
  simp only [pinFields,e,chosen] at raw
  have eqn : (pub 0).val+31+j.val = (pub 0).val+field := by omega
  rw [eqn] at raw
  exact (congrArg Fin.val raw).trans (word_val w value fit)

/-- Read from a complete freshly installed extension. -/
theorem resident_operand {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {field value : ℕ} (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value :=
  resident_operand_at pub m old fresh profile gates outputs width off ell d n blocks b h s (fun j _ => installed j) chosen fit

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNativeDemandPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (width : ∀ j, bits (live j) = dir.block)

local notation3 (prettyPrint := false) "pp" => privatePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "lp" => livePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "owner" => Sum.elim
  (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin C → Fin C)) (cell ∘ old)
local notation3 (prettyPrint := false) "index" => numbered (reserveID (C:=C) (suppliedID N cell edges ports))
local notation3 (prettyPrint := false) "size" => Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap))
  (fun _ : Fin dir.entries => dir.description)

/-- Place the original description and live inputs of the fixed network in
their typed native slots before any profile or writer execution. -/
noncomputable def referenceBank : Directory.BankPlacement dir pp lp _ owner index size where
  key := { toFun := Sum.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))
           inj' := by
             rintro (a|j) (b|k) h
             · exact congrArg Sum.inl (Sum.inr.inj h)
             · cases h
             · cases h
             · exact congrArg Sum.inr (live.injective ((suppliedPort N cell).injective (Sum.inl.inj (Sum.inl.inj h)))) }
  width_eq := by rintro (j|j); exacts [rfl,width j]
  entry := keyPair N cell edges ports dir old live gap

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- Vertices written for a strict endpoint role in one ordered symbol row. -/
def strictVertices (n d blocks : ℕ) := (2*blocks*(d.choose 2)^n)*2^n

/-- The number of vertex records belonging to the first `q` endpoint views of
this team's public traversal. -/
def vertexPrefix (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (n blocks q : ℕ) :=
  ∑ k ∈ Finset.range q, if owner (k/l.d) = l.teamID ∧ k/l.d ≠ k%l.d
    then strictVertices n l.d blocks else 0

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalNativeAssignments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Cube.Scatter.Assignment
open scoped BigOperators Classical

variable {D m vMax : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} (N : Network D P bits)
    (cell : N.Site → Cell) (edgeID : N.Edge ↪ Fin m) (siteID : N.Site ↪ Fin vMax) (aux : N.Site → ℕ)

/-- The internal-wire part of the actual flat choice vector of a cell. -/
noncomputable def privateWires (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (guessedSize N cell c) → Bool := fun i => raw (Fin.castAdd (siteSize N cell c aux) i)

/-- The site-staging part of the same choice vector. -/
noncomputable def privateStaging (c : Cell) (raw : Fin (externalBase N cell c aux) → Bool) :
    Fin (siteSize N cell c aux) → Bool := fun i => raw (Fin.natAdd (guessedSize N cell c) i)

@[simp] theorem privateWires_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateWires N cell aux c (Fin.append g st) = g := by
  funext i
  exact Fin.append_left ..

@[simp] theorem privateStaging_append (c : Cell) (g : Fin (guessedSize N cell c) → Bool)
    (st : Fin (siteSize N cell c aux) → Bool) : privateStaging N cell aux c (Fin.append g st) = st := by
  funext i
  exact Fin.append_right ..

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The public cube selectors followed by the actual shared and team-private payload
indices. The assignment of symbols to teams can depend on the entire selector tuple. -/
abbrev Routed := (u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u)

variable {Hidden : Type*}

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterArenaAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources
open CubeHeaderInstall

/-- Team-row ABI with the actual native owner, powers, and directed-view arrays in this arena. -/
def Layout.scanner (a : Layout) (frame team axis selectors : ℕ) : TeamRowPrepare.Layout :=
  ⟨frame,a.header.header,a.header.d,axis,selectors,a.ownerBase,a.pairBase,a.pairStride,team⟩

/-- Order of the immutable arrays installed after the directory of owned vertices. -/
theorem Layout.source_order (a : Layout) : a.publicBase ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.ownerBase ∧ a.ownerBase+a.header.d ≤ a.pairBase := by
  simp only [powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,groupWeights,teamTotals,
    ownerBase,pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory]
  omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedArenaSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter CubeHeaderInstall

/-- All physically read metadata at a particular team, after scheduling and
delivery. The mutable row scratch has no prescribed contents. -/
structure Layout.ScannerWords (a : Layout) (frame team axis : ℕ)
    (owner : Fin a.header.d → ℕ) (pub : Arg → ℕ) (m : ℕ → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) : Prop where
  frameBase : pub 0 = frame
  setup : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n pub m
  actual : m a.header.header = a.header.header+13
  claimed : m (a.header.header+1) = a.header.header+13+a.header.entries
  table : CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows
  teamID : m frame = team
  labelCount : m (frame+56) = a.alphabet
  ownersBase : m (frame+77) = a.ownerBase
  triples : m (frame+78) = a.vertexBase
  views : m (frame+85) = a.pairBase
  spacing : m (frame+86) = a.pairStride
  singleBase : m (frame+88) = a.singleBank
  chosen : m (a.header.header+5) = axis
  selectorCount : m (a.header.header+6) = a.rowSelectorBits
  owners : ∀ g : Fin a.header.d, m (a.ownerBase+g.val) = owner g

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowLabelArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM CubeHeaderInstall

/-- The chooser's contiguous scratch chain ends below the power table. -/
theorem label_arena_order (a : CubeArena.Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.heads ≤ a.nodes ∧
    a.nodes ≤ a.demands ∧ a.demands ≤ a.cableMean ∧ a.cableMean ≤ a.dataMean ∧
    a.dataMean ≤ a.widthBase ∧ a.alphabet ≤ a.widthBase ∧ a.widthBase ≤ a.ordinalBase ∧
    a.ordinalBase ≤ a.powerBase := by
  have first := (arenaExtents a).1
  unfold Inputs.packetBase at first
  dsimp only [CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase,CubeArena.Layout.singleBank,
    CubeArena.Layout.heads,CubeArena.Layout.nodes,CubeArena.Layout.demands,CubeArena.Layout.cableMean,
    CubeArena.Layout.dataMean,CubeArena.Layout.widthBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.powerBase]
  omega

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteDataLayouts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM

/-- Cell receiving addresses, using the actual declared coordinate and its positional divisor. -/
def Layout.cellWriter (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) : CellBanks.Layout :=
  ⟨frame,a.cells,a.header.d,a.publicBase,a.ownerBase,a.hostDirectory,a.cellBank,a.cellStride,
    a.powerBase,a.header.header,controls,axis.val,a.header.d^axis.val⟩

/-- Address ordering around the two native output directories. -/
theorem Layout.writer_order (a : Layout) :
    a.header.header+13 ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.groupWeights ∧
    a.groupWeights ≤ a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory ∧
    a.pairDirectory+3*a.alphabet^2 = a.hostDirectory ∧ a.hostDirectory+2*a.cells = a.records ∧
    a.records+7*a.maxRows ≤ a.pairBase ∧ a.pairBase ≤ a.stop := by
  obtain ⟨_,heads,_,_,_,_,power,_,_,_,_,_⟩ := a.group_order
  have hp : a.header.packetBase ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
    omega
  dsimp only [CubeHeaderInstall.Inputs.packetBase] at hp
  refine ⟨by omega,?_,?_,rfl,rfl,rfl,?_,?_⟩
  · dsimp only [Layout.groupWeights,Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,
      Layout.cableMean,Layout.demands,Layout.nodes,Layout.heads]; omega
  · dsimp only [Layout.ownerBase,Layout.teamTotals]; omega
  · dsimp only [Layout.pairBase,TableLayout.reserveEnd]; omega
  · dsimp only [Layout.stop,Layout.cellBank]; omega

/-- All field arithmetic of the cell-bank installer fits into the one physical arena. -/
theorem Layout.cellWriter_fits (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) {w : ℕ}
    (positive : 0 < a.header.d) (low : frame+112 ≤ a.header.header)
    (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    (a.cellWriter frame controls axis).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have hp : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have ha := axis.isLt
  constructor <;> dsimp only [cellWriter] <;> first | exact positive | exact pow_pos positive _ | exact room | omega

/-- The same allocator also covers unscaled pair ranks, binary vertex numbers, and
all scaled packet ordinals, even if no physical blocks are required. -/
theorem Layout.pairWriter_fits (a : Layout) (frame : ℕ) {w : ℕ}
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : frame+112 ≤ a.header.header) (room : a.stop < 2^w) : (a.pairWriter frame).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have group : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have positive : 0 < a.header.d := by omega
  have sym : a.header.d ≤ a.alphabet := by
    exact (pow_one a.header.d ▸ Nat.pow_le_pow_right positive (by omega : 1 ≤ a.n+1))
  have binary : 2^(a.n+1) ≤ a.alphabet := Nat.pow_le_pow_left two _
  have alph : 0 < a.alphabet := pow_pos positive _
  have small := Nat.le_mul_of_pos_right a.alphabet alph
  have square := Nat.mul_le_mul sym sym
  have pkt : a.packetEnd ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank]; omega
  have used := Nat.le_mul_of_pos_right ((a.alphabet*a.alphabet)*2*a.header.blocks) bank
  have exactEnd : a.packetEnd = a.header.packetBase + (a.alphabet*a.alphabet)*2*a.header.blocks*
      Cube.Tally.bankWidth a.n a.b a.h a.K a.s := by simp [Layout.packetEnd,CubeHeaderInstall.bankStop,mul_pow,Layout.alphabet]
  have count : (a.pairWriter frame).count = a.alphabet*a.alphabet := rfl
  rw [pow_two] at pair
  refine ⟨positive,?_,?_,?_,?_,?_,?_,?_⟩
  · change a.n+1 < _; omega
  · change a.header.d*a.header.d < _; omega
  · change 2^(a.n+1) < _; omega
  · change 2*((a.pairWriter frame).count)*(a.header.blocks+1) < _
    rw [count,Nat.mul_add,Nat.mul_one,Nat.mul_comm 2 (a.alphabet*a.alphabet)]
    omega
  · change a.pairDirectory+3*((a.pairWriter frame).count) < _
    rw [count]; omega
  · change frame+91 < _; omega
  · change a.header.header+7 < _; omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedStartupExtension
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots GeometryAdvice

variable {w : ℕ} (l : Layout) (raw team subtotal : ℕ) (old : Fin 81 → Word w)

/-- Every statically selected cube word is already installed in the signed task
frame. The other positions retain their actual signed and residue operands. -/
theorem Layout.cube_extension_signed :
    l.cube.extension (l.extension raw team subtotal old) = l.extension raw team subtotal old := by
  funext i
  by_cases selected : l.cube.operand (31+i.val) = none
  · exact l.cube.extension_other _ i selected
  · have separate : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ) := by
      intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> exact selected (by rw [h]; rfl)
    rw [l.extension_cube raw team subtotal old i separate]
    simp only [CubeArena.Layout.extension]
    cases h : l.cube.operand (31+i.val) with
    | none => exact (selected h).elim
    | some _ => rfl

theorem sameWord (v : Word w) : TeamTapeInputEmit.word w v.val = v :=
  Fin.ext (Nat.mod_eq_of_lt v.isLt)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
/-- Writing the seven bootstrap scalars and eleven geometry words before or
after the signed task operands gives the identical literal read by the processor. -/
theorem Layout.extension_joint (fresh profile gates outputs width off ell d n blocks b h s : ℕ) :
    CubeHeaderInstall.jointFields (l.extension raw team subtotal old) fresh profile gates outputs width off ell d n blocks b h s =
      l.extension raw team subtotal (CubeHeaderInstall.jointFields old fresh profile gates outputs width off ell d n blocks b h s) := by
  funext i
  fin_cases i <;> first | rfl | exact (sameWord _).symm

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPrepCoupling
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

variable {dim b h K sym w : ℕ}
variable (id : TableEntry dim b h K sym → ℕ)
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

abbrev ownerProgram := TeamRows.ownedGroups dim b h K sym
abbrev groupProgram := scheduleGroups dim (selectorWidth dim K h)

/-- Native profile, geometric placements, row checks and physical routing directory. -/
def schedule (dim K h : ℕ) : Code := beforeRoute epochPlacement (scheduleGroups dim (selectorWidth dim K h))

/-- Post-scatter banks and report control records prepared from actual incoming bits. -/
def controls : Code := .block [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]

/-- Assemble the actual compact cell tasks from the published report and host-cell banks. -/
def arguments : Code := .block [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare,TypedBatch.entry]

noncomputable abbrev prepared := prepareExpansion epochPlacement (groupProgram (dim := dim) (K := K) (h := h))
  (signedInputs id (ownerProgram (dim := dim) (b := b) (h := h) (K := K) (sym := sym)))

abbrev following {c : Code} {s : Bank w} {m : Memory w}
    (p : Returns c pub mac s m) (d : Code) := Returns d pub mac p.val.2.1 p.val.2.2

/-- One real return at each cut of the evaluation before the private calls. Each
later stage begins in the exact register bank and memory produced by its predecessor. -/
structure Visits (s : Bank w) (m : Memory w) where
  /-- Fitted profile and concrete emitted public tables. -/
  profile : Returns (schedule dim K h) pub mac s m
  /-- Complete four-pass routing return. -/
  routing : following pub mac profile route
  /-- Installed constant words and cube recipe tables. -/
  constants : following pub mac routing (CubeConstants.install id)
  /-- Owned packet and singleton scans. -/
  owned : following pub mac constants (TeamRows.ownedGroups dim b h K sym)
  /-- Zero tail checks, host copies and emitted cell controls. -/
  controls : following pub mac owned SignedPrep.controls
  /-- Actual bottom report choices. -/
  reports : following pub mac controls DiagonalTallyCellReports.prepareCellReports
  /-- Serialized arguments to the private cell dispatcher. -/
  arguments : following pub mac reports SignedPrep.arguments

theorem input_iff (owned : Code) {s m es t mt} :
    Runs pub mac (signedInputs id owned) s m es t mt ↔
      Runs pub mac (.seq (CubeConstants.install id) (.seq owned (.seq controls
        (.seq DiagonalTallyCellReports.prepareCellReports arguments)))) s m es t mt := by
  let a := [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]
  let l := [DiagonalTallyCellReports.prepareCellReports,FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,
    CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]
  change Runs pub mac (.seq _ (.seq owned (.block (a++l)))) _ _ _ _ _ ↔
    Runs pub mac (.seq _ (.seq owned (.seq (.block a) (.block l)))) _ _ _ _ _
  simp only [Runs.seq_iff, Runs.block_append_iff (a := a) (b := l) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]

theorem cut {c : Code} {s m} (p q : Returns c pub mac s m) {l l' : List (TeamRAM.Event w)}
    (e : p.val.1 ++ l = q.val.1 ++ l') : p=q ∧ l=l' := by
  obtain ⟨ev,st,mm⟩ := p.property.eq_of_shared_events q.property e
  exact ⟨Subtype.ext (Prod.ext ev (Prod.ext st mm)),List.append_cancel_left (ev ▸ e)⟩

theorem preparation_iff {s m es t mt} : Runs pub mac (prepared id) s m es t mt ↔
    Runs pub mac (.seq (schedule dim K h) (.seq route (signedInputs id (TeamRows.ownedGroups dim b h K sym)))) s m es t mt :=
  Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program,scheduleGroups dim (selectorWidth dim K h)])
    (b := [route,signedInputs id (TeamRows.ownedGroups dim b h K sym)]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- Every successful native preparation gives one chronological sequence of physical
stage returns, including its exact final bank and memory. This also covers early
rejection in any individual stage. -/
noncomputable def visitsEquiv (s : Bank w) (m : Memory w) :
    Visits id pub mac s m ≃ Returns (prepared id) pub mac s m := by
  let go (v : Visits id pub mac s m) : Returns (prepared id) pub mac s m :=
    ⟨(v.profile.val.1 ++ (v.routing.val.1 ++ (v.constants.val.1 ++ (v.owned.val.1 ++
      (v.controls.val.1 ++ (v.reports.val.1 ++ v.arguments.val.1))))),v.arguments.val.2),
      (preparation_iff id pub mac).mpr (v.profile.property.seq (v.routing.property.seq
        ((input_iff id pub mac _).mpr (v.constants.property.seq (v.owned.property.seq
          (v.controls.property.seq (v.reports.property.seq v.arguments.property)))))))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨p,r,c,o,d,f,a⟩ ⟨p',r',c',o',d',f',a'⟩ eq
    have vals := congrArg Subtype.val eq
    change (p.val.1++(r.val.1++(c.val.1++(o.val.1++(d.val.1++(f.val.1++a.val.1))))),a.val.2) =
      (p'.val.1++(r'.val.1++(c'.val.1++(o'.val.1++(d'.val.1++(f'.val.1++a'.val.1))))),a'.val.2) at vals
    obtain ⟨head,last⟩ := Prod.mk.inj vals
    obtain ⟨rfl,head⟩ := cut pub mac p p' head
    obtain ⟨rfl,head⟩ := cut pub mac r r' head
    obtain ⟨rfl,head⟩ := cut pub mac c c' head
    obtain ⟨rfl,head⟩ := cut pub mac o o' head
    obtain ⟨rfl,head⟩ := cut pub mac d d' head
    obtain ⟨rfl,head⟩ := cut pub mac f f' head
    obtain rfl : a=a' := Subtype.ext (Prod.ext head last)
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨_,_,_,_,rfl,rp,rest⟩ := Runs.seq_iff.mp ((preparation_iff id pub mac).mp run)
    obtain ⟨_,_,_,_,rfl,rr,inputs⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rc,rest⟩ := Runs.seq_iff.mp ((input_iff id pub mac _).mp inputs)
    obtain ⟨_,_,_,_,rfl,ro,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rd,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rf,ra⟩ := Runs.seq_iff.mp rest
    exact ⟨⟨⟨(_,_,_),rp⟩,⟨(_,_,_),rr⟩,⟨(_,_,_),rc⟩,⟨(_,_,_),ro⟩,
      ⟨(_,_,_),rd⟩,⟨(_,_,_),rf⟩,⟨(_,_,_),ra⟩⟩,rfl⟩

theorem schedule_native (n K h : ℕ) : (schedule n K h).nativeOnly=true := by
  simp only [schedule,beforeRoute,Code.block,Code.nativeOnly,OAI.Computability.BorderVNP.RoutingISA.Evaluator.groups_native,
      show epochPlacement.nativeOnly=true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,Bool.and_self]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallySignedHeaderSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalResidueRAM PackedHistoryCircuit
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader Packing

variable {w reserve axes groups cap width : ℕ} (l : Layout)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable (pub : Arg → Word w) (raw team : ℕ)

/-- All post-cell reads supplied by the parsed boot image, apart from the packet
lookup tables and count published by subsequent native stages. -/
structure HeaderSeed (mem : Memory w) : Prop where
  /-- Length-only allocator words, including the machine's real word width. -/
  seed : SelectedSeed l.after pub mem raw l.dim l.cube.teams team width
  /-- The true dimension preceding the scalar positions in the cube suffix. -/
  parameters : (mem ((pub 0).val+95)).val=l.p.parameters
  /-- The entire transmitted claim in its native packed-word input format. -/
  subtotal : DiagonalTallyBits.WordsAt mem raw p.tallyWords

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSupportedPrefixDomain
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {R n w axes b h K s : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    {X : Type} {positive : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)

/-- A shared exterior has pre-call support if it agrees at startup and every
team can finish its preparation on the physical banks supplied by that startup. -/
def preCallSupport (id : TableEntry axes b h K s → ℕ) (x : X) : Prop :=
  ∃ hx : positive x, jointSupport id (U ⟨x,hx⟩)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSignedDeployment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field

local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)

/-- With all three real overlays the transmitted extended frame is the signed
routing publisher's own full array, including the descriptor, count and cube fields. -/
theorem ChosenReader.deployedFrozenSites_fields (u : Fin (R+1)) :
    let off := (A₀).literal/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let raw := SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell =
      signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
        fresh reserve (Table.size t) o field off ell := by
  intro off ell raw
  exact signed_geometry_packet task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
    fresh reserve (Table.size t) o field off ell

end Diagonal

end BorderVNP
end Computability
end OAI

end


