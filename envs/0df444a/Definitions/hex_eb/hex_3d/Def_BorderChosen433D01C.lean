-- Prove2me | Definitions.hex_eb.hex_3d.Def_BorderChosen433D01C
-- name    : BorderChosen433D01C
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:24:34.002501+00:00
-- url     : https://prove2.me/theorems/eb3d1638-e9b2-5ead-ad06-ed522a3bcbe8
-- title:
--   Packet fields and descriptors for geometry at a site
-- statement:
--   The definitions specify the field widths, record encodings and descriptor inputs of a packet. They describe the exterior input and the geometry words used at a site, with a polynomial bound on the work of a lane. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellPacketGeometrySiteWords.lean

import Definitions.hex_82.hex_d0.Def_BorderChosen433D01CB

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Cube.Physical.VertexIndex
end OAI.Computability.BorderVNP.Cube.Physical.VertexIndex
namespace OAI.Computability.BorderVNP.Diagonal.ExternalSew.FieldExport
end OAI.Computability.BorderVNP.Diagonal.ExternalSew.FieldExport
namespace OAI.Computability.BorderVNP.Diagonal.ExternalSew.Fragments
end OAI.Computability.BorderVNP.Diagonal.ExternalSew.Fragments
namespace OAI.Computability.BorderVNP.Packing.BankSite
end OAI.Computability.BorderVNP.Packing.BankSite
namespace OAI.Computability.BorderVNP.Packing.CellAddressCircuit
end OAI.Computability.BorderVNP.Packing.CellAddressCircuit
namespace OAI.Computability.BorderVNP.Packing.CellAddressPhysical
end OAI.Computability.BorderVNP.Packing.CellAddressPhysical
namespace OAI.Computability.BorderVNP.Packing.GridPlacement
end OAI.Computability.BorderVNP.Packing.GridPlacement
namespace OAI.Computability.BorderVNP.RoutingISA.TypedTaskBuilder
end OAI.Computability.BorderVNP.RoutingISA.TypedTaskBuilder
namespace OAI.Computability.VPVNP.BooleanTranscript
end OAI.Computability.VPVNP.BooleanTranscript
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
-- OAI.Computability.BorderVNP.CellPacketFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

theorem small_cons {x U : ℕ} {xs : List ℕ} (hx : x ≤ max 3 U) (h : Small U xs) :
    Small U (x::xs) := by
  intro y hy; rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

theorem small_append {U : ℕ} {xs ys : List ℕ} (h : Small U xs) (g : Small U ys) :
    Small U (xs++ys) := by
  intro x hx; rcases List.mem_append.mp hx with hx|hx
  · exact h x hx
  · exact g x hx

theorem small_list {α : Type} {U : ℕ} (f : α → List ℕ) (xs : List α)
    (hlen : xs.length ≤ U) (h : ∀ x ∈ xs, Small U (f x)) : Small U (fieldList f xs) := by
  apply small_cons (hlen.trans (le_max_right ..))
  intro i hi
  obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
  exact h x hx i hi

theorem small_vector {xs : List ℕ} {U : ℕ}
    (hl : xs.length ≤ U) (hs : Small U xs) : Small U (vector xs) :=
  small_cons (hl.trans (le_max_right ..)) hs

theorem port_fields {p : Port} {U : ℕ} (hp : Profile.PortBound U p) : Small U (port p) := by
  rcases hp with ⟨hb,hc,hl⟩
  intro x hx
  simp only [port,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> omega

theorem factor_fields (f : Factor) {U : ℕ} (h : FactorFields f U) : Small U (factor f) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,_⟩ := h
    apply small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
    apply small_vector (by simpa using hr)
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    cases b with
    | false => exact (show 0 ≤ max 3 U from Nat.zero_le _)
    | true => exact (show 1 ≤ max 3 U by omega)
  | gadget ws ids =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,hids⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
      (small_vector hr (fun i hi => (hids i hi).trans (le_max_right ..)))
  | unary w p =>
    obtain ⟨⟨_,hw,hp⟩,_⟩ := h
    apply small_append _ (port_fields hp)
    intro x hx; simp at hx; omega

theorem record_fields (r : Record) {U : ℕ} (h : RecordFields r U) : Small U (record r) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := h
    exact small_append (by intro x hx; simp at hx; omega) (port_fields hp)
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega) (port_fields hp)) (port_fields hq)
  | box id base c stride =>
    obtain ⟨_,hi,hb,hc,hs⟩ := h
    intro x hx; simp [record] at hx; omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,hh,hr,hp,hrs⟩,hvalues⟩ := h
    apply small_append (small_append (small_append (small_append ?_ (port_fields hp)) ?_) ?_) ?_
    · intro x hx; simp at hx; omega
    · intro x hx; simp at hx; omega
    · exact small_vector hh (fun i hi => (hvalues i hi).trans (le_max_right ..))
    · apply small_list _ _ hr
      intro rt ht
      obtain ⟨ht,hl,ho,hc⟩ := hrs rt ht
      apply small_append (small_append ?_ (port_fields ho)) (port_fields hc)
      intro x hx; simp at hx; omega

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDescriptorInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (slot : N.Edge ↪ Fin M) {A : Type} (bin : N.Edge → Option A)

/-- No bin width changes when a physical layout is reordered. -/
theorem dense_count (a : A) :
    count (Names.denseLayout N slot) (denseBin N slot bin) a = count N bin a := by
  classical
  rw [count_eq_sum,count_eq_sum,← (Names.denseSlot N slot).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  change (if bin ((Names.denseSlot N slot).symm (Names.denseSlot N slot e)) = some a
      then (Names.denseLayout N slot).width (Names.denseSlot N slot e) else 0) = _
  rw [Equiv.symm_apply_apply]
  split_ifs
  · exact Names.width_slot N _ _ e
  · rfl

/-- Sparse occupied/charged input rows represent the reordered physical layout as well. -/
theorem dense_represents {σ : Type*} {k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (code : A ↪ Fin (2^k)) (x : σ → Bool) (h : PublicPopulation.Represents p N bin slot code x) :
    PublicPopulation.Represents p (Names.denseLayout N slot) (denseBin N slot bin)
      (denseRows N slot) code x where
  active e := h.active _
  absent u hu := h.absent u (fun ⟨e,he⟩ => hu ⟨Names.denseSlot N slot e,by
    simpa [denseRows] using he⟩)
  address e a he := h.address _ a he
  width e a he := (h.width _ a he).trans (by
    obtain ⟨f,rfl⟩ := (Names.denseSlot N slot).surjective e
    rw [Equiv.symm_apply_apply]
    exact (Names.width_slot N _ _ f).symm)

/-- An uncharged physical cable uses the intact tail descriptor. -/
theorem live_frozen [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ) (names : A → ℕ)
    (e : N.Edge) (h : bin e = none) (b : Band D) :
    liveDescriptor N slot bin perm m names e b =
      frozenDescriptor (Names.denseLayout N slot) 0 (Names.denseSlot N slot e) b := by
  unfold liveDescriptor
  split
  · rfl
  · rename_i a ha
    cases h.symm.trans ha

/-- A charged physical cable receives the descriptor of its actual labeled bin. -/
theorem live_charged [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ) (names : A → ℕ)
    (e : N.Edge) (a : A) (h : bin e = some a) (b : Band D) :
    liveDescriptor N slot bin perm m names e b =
      descriptor (Names.denseLayout N slot) (denseBin N slot bin) perm m names
        (⟨Names.denseSlot N slot e,by simpa only [denseBin,Function.comp_apply,Equiv.symm_apply_apply] using h⟩ :
          {c // denseBin N slot bin c = some a}) b := by
  unfold liveDescriptor
  split
  · rename_i ha
    cases ha.symm.trans h
  · rename_i a' ha
    obtain rfl := Option.some.inj (h.symm.trans ha)
    rfl

/-- The offset of a live cable plus its own width fits in its bin. -/
theorem offset_width_le (a : A) (e : N.Edge) (h : bin e = some a) :
    cableOffset N bin a e + N.width e ≤ count N bin a := by
  classical
  rw [cableOffset_eq_sum,count_eq_sum]
  have hsingle : N.width e = ∑ f : N.Edge, if f = e then N.width f else 0 := by simp
  conv_lhs => rhs; rw [hsingle]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  by_cases he : f = e
  · subst f
    simp [h]
  · by_cases hb : bin f = some a <;> by_cases ht : cableName N f < cableName N e <;> simp [he,hb,ht]

/-- No cut extends past the input bin, including when one of its direction pools is empty. -/
theorem bandEnd_le {D : ℕ} (n : ℕ) (take : Fin D → ℕ) (h : ∀ d, take d ≤ n/D)
    (b : Band D) (r : Bool) : PoolCircuit.bandEnd n (n/D) take b r ≤ n := by
  have hD : D*(n/D) ≤ n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n D
  have hx (k : ℕ) (hk : k ≤ D) : k*(n/D) ≤ n := (Nat.mul_le_mul_right _ hk).trans hD
  have hs (d : Fin D) : d.val*(n/D)+take d ≤ n :=
    (Nat.add_le_add_left (h d) _).trans ((Nat.succ_mul d.val (n/D)) ▸ hx _ d.isLt)
  rcases b with _ | ⟨d,t⟩
  · cases r
    · exact hD
    · exact le_rfl
  · cases t <;> cases r
    · exact hs d
    · exact hx _ d.isLt
    · exact hx _ d.isLt.le
    · exact hs d

/-- Every live row fits the word width whenever bin totals and individual cable widths fit. -/
theorem live_fits [NeZero D] (perm : Fin D → Equiv.Perm A) (m w : ℕ) (names : A → ℕ)
    (fit : ∀ a, count N bin a < 2^w) (e : N.Edge) (he : N.width e < 2^w) (b : Band D) :
    let d := liveDescriptor N slot bin perm m names e b
    d.start + d.width < 2^w ∧ d.lo < 2^w ∧ d.hi < 2^w := by
  let L := Names.denseLayout N slot
  let c := Names.denseSlot N slot e
  let f := denseBin N slot bin
  have hw : L.width c = N.width e := Names.width_slot N _ _ e
  cases hb : bin e with
  | none =>
    dsimp only
    rw [live_frozen N slot bin perm m names e hb b]
    change 0 + L.width c < 2^w ∧ 0 < 2^w ∧ (if b.isNone then L.width c else 0) < 2^w
    rw [Nat.zero_add,hw]
    exact ⟨he,Nat.two_pow_pos _,by split <;> first | exact he | exact Nat.two_pow_pos _⟩
  | some a =>
    have ha : f c = some a := by simpa only [f,c,denseBin,Function.comp_apply,Equiv.symm_apply_apply] using hb
    have hc : count L f a < 2^w := (dense_count N slot bin a).trans_lt (fit a)
    let cuts := bandCuts (count L f a) (count L f a / D) (take L f perm m a) b
    dsimp only
    rw [live_charged N slot bin perm m names e a hb b]
    change cableOffset L f a c + L.width c < 2^w ∧ cuts.1 < 2^w ∧ cuts.2 < 2^w
    exact ⟨(offset_width_le L f a c ha).trans_lt hc,
      (bandEnd_le _ _ (take_le L f perm m a) b false).trans_lt hc,
      (bandEnd_le _ _ (take_le L f perm m a) b true).trans_lt hc⟩

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedBudget

open VPVNP TeamPrivateTape TeamSite.Processor TeamPrivateMeterCall Filter

/-- Fixed constant for the concrete timed macro and its two dispatch jumps. -/
def meterCoefficient (m g : ℕ) := (2*g+4)+(2*g+9)+(3*((m+1)*g)+2)+(2*((m+1)*g)+12)

/-- At most one timed call is charged per source instruction. A burst of `q` words
contributes exactly `q*w` input bits in the physical word spelling. -/
def calls {w : ℕ} (K N : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  (es.map fun z => K*(N+1+z.action.extra*w)).sum

/-- The clock for the actual instruction block with metered private callbacks.
Charging the original instruction loop as well includes all register guards,
record emission, finite-PC handoffs and the terminal fetch. -/
def body {w : ℕ} (m g K N : ℕ) (es : List (TeamRAM.Event w)) :=
  Row.nativeCost w m g (N+1) es + calls K N es

end TeamSite.TimedBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridExternal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
variable (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)

/-- Public interval ports attached to their owning sites. The internal cables and boxes
of the physical network retain their actual indices. -/
abbrev packExternal : Network D A width where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := owner
  position := N.position
  in_ball := N.in_ball

/-- Grouping every copy into the same interval port yields one public external
descriptor of width `b*width a`, exactly like the `b` slices of each internal cable. -/
abbrev groupedRepeat (b : ℕ) : Network D A (fun a => b*width a) :=
  (N.repeatGrid b).packExternal (fun a => b*width a) owner

end Crossing.Network

namespace Diagonal.CellEntries

open Crossing
variable {D b : ℕ} {P A : Type} {N : Network D P (fun _ => 1)}
variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
variable (width : A → ℕ) (lane : P ↪ (a : A) × Fin (width a)) (owner : A → N.Site)
variable (aligned : ∀ p, owner (lane p).1 = N.attach p)

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketCopyHeaderLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- One backwards step reads the next bit and appends it to the accumulator. -/
def headerStep : Code := .block [.binary .sub 21 21 1, .load 16 21,
  .binary .add 22 22 22, .binary .add 22 22 16]

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketCopyHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

def headerInit : Code := .seq (.copy 21 15) (.copy 22 0)
def headerFinish : Code := .seq (.copy 14 15) (.binary .add 15 15 22)

/-- Parse a little-endian length field and replace its address pair by the payload address pair. -/
def header : Code := .seq headerInit (.seq (.whileLt 14 21 headerStep) headerFinish)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A public word range is encoded in place. A private box length is decoded from
the actual received header before copying the opaque payload. -/
def dispatch : Code := .ifEq 10 0 (encoder true) (.seq CellPacketCopy.header (CellPacketCopy.copy true))

/-- The full native iteration first obtains its three-word descriptor. -/
def oneChunk : Code := .seq loadChunk dispatch

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketFinishSuffix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- After the final field marker, copy the separately addressed external bits verbatim. -/
def writeSuffix : Code := .seq CellPacketCopy.appendOne
  (.seq (.block [.copy 14 4, .binary .add 15 4 5]) (CellPacketCopy.copy false))

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExterior
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open RationalHitting.StackLanguage VPVNP.BurstRAM

/-- A true interval of a cell's supplied bank. The native descriptor is exactly
the triple consisting of the relative logical start, physical source and width. -/
structure Span where
  /-- Relative index of the first logical bit. -/
  start : ℕ
  /-- Absolute RAM address at which the received interval begins. -/
  source : ℕ
  /-- The contiguous bit values at the source address. -/
  bits : List Bool
  deriving DecidableEq

/-- Exclusive dense logical endpoint. -/
def Span.stop (s : Span) := s.start+s.bits.length

/-- All intervals are ordered and disjoint and lie within the logical extent. -/
def Ordered (width : ℕ) : ℕ → List Span → Prop
  | pos,[] => pos ≤ width
  | pos,s::ss => pos ≤ s.start ∧ Ordered width s.stop ss

/-- The compact field uses one marker and two prefix-free words per live
interval. The final marker introduces the trailing zero length and raw report bits. -/
def encode (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => false :: (codeWord (width-pos).bits ++ tail)
  | pos,s::ss => true :: (codeWord (s.start-pos).bits ++ codeWord s.bits ++ encode width tail s.stop ss)

/-- Private restoration of the supplied slots, in the unchanged logical slot order. -/
def expand (width : ℕ) (tail : List Bool) : ℕ → List Span → List Bool
  | pos,[] => List.replicate (width-pos) false ++ tail
  | pos,s::ss => List.replicate (s.start-pos) false ++ s.bits ++ expand width tail s.stop ss

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellVisitWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting

/-- Bounding a natural by a fixed polynomial costs only linearly many digits in the
binary width of its argument, with the actual leading coefficient and exponent accounted for. -/
theorem size_of_polynomial_field {x n C k : ℕ} (hx : x ≤ C*(n+2)^k) :
    x.size ≤ C.size + k*(n.size+1) := by
  have hb : n+2 ≤ 2^(n.size+1) := by
    have h := Nat.lt_size_self n
    have hp : 0 < 2^n.size := pow_pos (by decide) _
    rw [pow_succ]
    omega
  rw [Nat.size_le,pow_add,Nat.mul_comm k (n.size+1),pow_mul]
  exact hx.trans_lt ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb k)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self C) (pow_pos (pow_pos (by decide) _) _)))

/-- Every input dimension fits in the physical logarithmic width, for every positive batch
count, including the zero-dimensional input. -/
theorem size_le_logWidth (n r : ℕ) (hr : 1 ≤ r) : n.size ≤ TeamScales.logWidth r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have rone : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have x : 0 < 2*(n : ℝ)*r := by positivity
  have ceil : Real.logb 2 (2*(n : ℝ)*r) ≤ (TeamScales.logWidth r n : ℝ) := Nat.le_ceil _
  have bound := (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) x).mp ceil
  rw [Real.rpow_natCast] at bound
  have strict : (n : ℝ) < 2*(n : ℝ)*r := by nlinarith only [npos, mul_nonneg npos.le (sub_nonneg.mpr rone)]
  rw [Nat.size_le]
  exact_mod_cast strict.trans_le bound

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

theorem scalar_records_le (ws : List ℕ) {L : ℕ} (h : ∀ x ∈ ws, x.size ≤ L) :
    (records (ws.map Nat.bits)).length ≤ ws.length*(2*L+2) := by
  induction ws with
  | nil => simp [records]
  | cons x ws ih =>
    have ht := ih fun y hy => h y (.tail _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.map_cons,records,List.length_cons,List.length_append,codeWord_length,Nat.size_eq_bits_len]
    rw [Nat.succ_mul ws.length]
    omega

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word

/-- Upstream public word rows, the cell keys of the descriptor rows, numerical
operand wires such as received site bases, and a profile validity wire. -/
abbrev Columns (p d k w : ℕ) (E : Type*) :=
  Stable.Input p k w ⊕ ((Fin (2^d) × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w : ℕ}

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryDescriptors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open Packing.Word RoutingISA.CellPacket CellSparse CellSparse.Packet.Source

/-- Source-word references of a public block, or the upstream absolute received-slot
operand of an original box. Neither alternative contains private factor bytes. -/
inductive Reference (N : ℕ) (E : Type*) where
  | words (first last : Fin N)
  | site (slot : E)
  | blank

variable {C N p d k w : ℕ} {E S : Type*}

-- Only the finite source ordinal is used in the public chunk expressions.

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySchema
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open VPVNP.VerifierNetwork PackedHistogram ParseBatchSort ParseBatchCounts Packing.Word

/-- Live source fields before inserting sort markers and power-of-two padding. -/
abbrev Pins (N M k w : ℕ) (E : Type*) :=
  (Fin N × (Fin k ⊕ Fin w)) ⊕ ((Fin M × Fin k) ⊕ ((E × Fin w) ⊕ Unit))

/-- Fixed raw ordering of the three fields of all source descriptors. -/
def coords (M : ℕ) : List (Fin M × Fin 3) :=
  (List.finRange M).flatMap fun i => [(i,0),(i,1),(i,2)]

variable {C N M p d k w : ℕ} {E σ : Type*} [Fintype σ] [Fintype E]

noncomputable def natBit (n : ℕ) (j : Fin k) := (numberWords k).symm (Fin.ofNat (2^k) n) j

noncomputable def keyPin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin k → T) (r : Markers.Row C n) (j : Fin k) : Expr T :=
  match r with
  | .start c | .stop c => .const (natBit c.val j)
  | .data i => .input (wire i j)
  | .pad => .const (natBit C j)

def valuePin {T : Type*} {n : ℕ}
    (wire : Fin n → Fin w → T) (r : Markers.Row C n) (j : Fin w) : Expr T :=
  match r with
  | .data i => .input (wire i j)
  | _ => .const false

noncomputable def field (C N M p d k w : ℕ) (E : Type*) :
    Columns p d k w E → Expr (Pins N M k w E)
  | .inl (i,.inl j) => keyPin (fun a b => .inl (a,.inl b)) (Markers.row C N i.val) j
  | .inl (i,.inr j) => valuePin (fun a b => .inl (a,.inr b)) (Markers.row C N i.val) j
  | .inr (.inl (i,j)) => keyPin (fun z b => .inr (.inl (((coords M)[z.val]).1,b)))
      (Markers.row C (coords M).length i.val) j
  | .inr (.inr x) => .input (.inr (.inr x))

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverLorentzSiteLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {I : Type*} [Fintype I]
  {d : ℕ} {L h : ℝ} {R : Type*} {p : Pack D P bits R}

/-- Noncharged wires use the empty code, which produces no intermediate equality site. -/
noncomputable def moveCode (r : SiteRoutes p I d L) (e : p.layout.Edge) : Option (allowedMoves I L) :=
  if he : r.active e then some (r.step e he) else none

/-- Endpoint carry of a catalog hop. A dummy code can be charged at its own source. -/
noncomputable def endCarry (d : ℕ) (t : Option (allowedMoves I L) × Fin (hopCount L h)) : I → Deck (d+1) :=
  t.1.elim 1 (fun s => reduceMove d (hopCarry (s,t.2) 1))

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySiteWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box Part boxPart plan)

variable {C : ℕ} {S Orig : Type}

/-- Annotate each public word by its cell owner before stable geometry sorting. -/
def tag (c : Fin C) (xs : List ℕ) : List (Fin C × ℕ) := xs.map (Prod.mk c)

/-- Extract one cell's public words, preserving raw ordinal order. -/
def select (c : Fin C) (rows : List (Fin C × ℕ)) : List ℕ :=
  rows.filterMap fun r => if r.1 = c then some r.2 else none

@[simp] theorem select_append (c : Fin C) (xs ys : List (Fin C × ℕ)) :
    select c (xs++ys) = select c xs ++ select c ys := List.filterMap_append

@[simp] theorem select_tag (c a : Fin C) (xs : List ℕ) :
    select c (tag a xs) = if a=c then xs else [] := by
  induction xs with
  | nil => simp [select,tag]
  | cons x xs ih =>
    by_cases h : a=c <;> simp [select,tag,h] at ih ⊢

/-- One list of consecutive geometry words per site, assigned to its selected cell. -/
def siteRows (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) : List (Fin C × ℕ) :=
  sites.flatMap fun s => tag (owner s) (emit s)

/-- Keep exactly the sites of this cell in their original order. -/
def owned (c : Fin C) (owner : S → Fin C) (sites : List S) := sites.filter fun s => decide (owner s = c)

/-- Filtering the native geometry source restricts the underlying site list. -/
theorem select_sites (c : Fin C) (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) :
    select c (siteRows owner emit sites) = (owned c owner sites).flatMap emit := by
  induction sites with
  | nil => rfl
  | cons s sites ih =>
    change select c (tag (owner s) (emit s) ++ siteRows owner emit sites) = _
    rw [select_append,select_tag,ih]
    by_cases hs : owner s = c <;> simp [owned,hs]

/-- One public field sequence per geometric cell. -/
def cellRows (emit : Fin C → List ℕ) := siteRows id emit (List.finRange C)

theorem filter_one (c : Fin C) (xs : List (Fin C)) (nodup : xs.Nodup) :
    owned c id xs = if c ∈ xs then [c] else [] := by
  induction xs with
  | nil => simp [owned]
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
    have tail := ih rest
    simp only [owned,id_eq] at tail ⊢
    by_cases same : a=c
    · subst a; simp [tail,fresh]
    · simp [same,Ne.symm same,tail]

/-- The public section for a named cell occurs exactly once. -/
theorem select_cells (c : Fin C) (emit : Fin C → List ℕ) :
    select c (cellRows emit) = emit c := by
  rw [cellRows,select_sites,filter_one _ _ (List.nodup_finRange C)]
  simp

/-- A public known box contributes its factor count and compact factors. Opaque
original boxes contribute a private delivery descriptor and zero public words. -/
def boxWords (boxes : List (Box Orig)) : List ℕ :=
  (boxes.map boxPart).flatMap CellSparse.Packet.Source.Part.publicBuffer

/-- The stable public streams are emitted by cell headers, original-site boxes,
cell row counts, original-site records and cell reports, in this order. -/
structure Directory (S Orig : Type) (C : ℕ) where
  /-- Original sites in the geometry source order. -/
  sites : List S
  /-- Current cell of each original site. -/
  owner : S → Fin C
  /-- Known public boxes and delivered opaque boxes at the site. -/
  boxes : S → List (Box Orig)
  /-- Compact public row records emitted by the site. -/
  rows : S → List Record
  /-- Private assignment bank length of each cell. -/
  privateWires : Fin C → ℕ
  /-- Multiplicity address vectors reported by each cell. -/
  reports : Fin C → List (List ℕ)

/-- Merged box ordinal list for the selected cell. -/
def Directory.cellBoxes (D : Directory S Orig C) (c : Fin C) :=
  (owned c D.owner D.sites).flatMap D.boxes

/-- Merged row list, in exactly the original geometry site order. -/
def Directory.cellRecords (D : Directory S Orig C) (c : Fin C) :=
  (owned c D.owner D.sites).flatMap D.rows

/-- Two scalar header words per cell. -/
def Directory.headers (D : Directory S Orig C) :=
  cellRows fun c => [D.privateWires c,(D.cellBoxes c).length]

/-- Public portion of the original box records. -/
def Directory.boxRows (D : Directory S Orig C) :=
  siteRows D.owner (fun s => boxWords (D.boxes s)) D.sites

/-- The leading count for each merged cell record list. -/
def Directory.counts (D : Directory S Orig C) :=
  cellRows fun c => [(D.cellRecords c).length]

/-- Actual per-site sparse row words, with no repeated merged-list count. -/
def Directory.recordRows (D : Directory S Orig C) :=
  siteRows D.owner (fun s => (D.rows s).flatMap record) D.sites

/-- Cell report count followed by the public report address vectors. -/
def Directory.reportRows (D : Directory S Orig C) :=
  cellRows fun c => fieldList vector (D.reports c)

/-- Public geometry word payload in fixed raw ordinal order. -/
def Directory.words (D : Directory S Orig C) :=
  D.headers ++ D.boxRows ++ D.counts ++ D.recordRows ++ D.reportRows

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse CellPacketGeometry
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Maximum encoded length of a single known paid box. One word counts its
factor and the next three describe the truth table before its lanes and entries. -/
noncomputable def paidWordLimit : ℕ :=
  Finset.univ.sup fun a : Fin e.count => Finset.univ.sup fun v : (e.net a).Site =>
    (3 + PaidBox.arity e a v + 2^PaidBox.arity e a v) + 1

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulationBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit
open scoped Classical

/-- The sort, segmented additions and row masking take at most cubic work per padded lane. -/
theorem laneCost_le (b k w : ℕ) : laneCost b k w ≤ 200*(b+k+w+1)^3 := by
  unfold laneCost
  ring_nf
  omega

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketSupplementalNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA

/-- Compute the row-count sum, the start of the public reports and both stream
lengths. All sidecar-dependent words come from the physical counter bank. -/
def prepare : Code := .block [.constant 0 0,.constant 1 1,
  .binary .add 7 2 1,.load 8 7,.binary .add 7 7 1,.load 9 7,
  .load 10 8,.load 11 4,.binary .add 7 4 1,.load 12 7,
  .binary .add 13 10 11,.binary .add 14 8 1,.binary .sub 15 9 1,
  .binary .sub 15 15 6,.binary .add 16 14 15,.store 5 13,.copy 20 2]

/-- Register sequence for the four triples written by the fixed descriptor emitter. -/
def fields : List Reg := [0,5,1,0,14,15,0,3,12,0,16,6]

/-- Fixed public machine instructions for changing the record count and the
four source intervals. No public instruction varies with the private site data. -/
def code : Code := .seq prepare (pushWords fields)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Cover BorderVNP.Cover.Frame Finset
open scoped Classical

theorem width_test_mono {E : Type*} [Fintype E] (f : E → ℕ) {s t : E → Prop}
    (h : ∀ x, s x → t x) : testedWidth f s ≤ testedWidth f t := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases hs : s x
  · simp [hs,h x hs]
  · simp [hs]

theorem localRecords_mono {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (ex : Bool) (prior payload : N.Site → ℕ) {s t : N.Site → Prop}
    (h : ∀ v, s v → t v) : localRecords N ex prior payload s ≤ localRecords N ex prior payload t := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (width_test_mono _ h)
    (width_test_mono _ (fun e => h (N.src e)))) (width_test_mono _ (fun e => h (N.dst e))))
      (width_test_mono _ (fun p => h (N.attach p)))

end Epoch

end BorderVNP
end Computability
end OAI

end


