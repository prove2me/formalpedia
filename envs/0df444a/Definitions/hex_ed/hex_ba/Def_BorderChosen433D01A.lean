-- Prove2me | Definitions.hex_ed.hex_ba.Def_BorderChosen433D01A
-- name    : BorderChosen433D01A
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:01:21.652253+00:00
-- url     : https://prove2.me/theorems/edba687c-c89b-55fb-b658-b64a0910f969
-- title:
--   Packed directories and headers for the routing machine
-- statement:
--   The definitions index the cells and banks of a packed grid and describe their capacities, row holes and directory entries. They also specify the header, instruction table and input length used by the routing machine. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedDirectoryISA.lean

import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02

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
-- OAI.Computability.BorderVNP.CoverDeckRouting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The routing alphabet is closed under reversing a step. -/
theorem routingGenerators_inv (s : Orderˣ) (hs : s ∈ routingGenerators) :
    s⁻¹ ∈ routingGenerators := by
  classical
  rcases Finset.mem_union.mp hs with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (by simpa using ht)

/-- Every routing letter acts on all levels of the congruence cover. -/
theorem routingGenerators_mem (s : Orderˣ) (hs : s ∈ routingGenerators) : s ∈ gamma 1 := by
  classical
  have base (t : Orderˣ) (ht : t ∈ seeds) : t ∈ gamma 1 := by
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
      exact (liftFirst r).property
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      exact gamma_le_one (p.1.val+1) (liftBase p.1 p.2).property
  rcases Finset.mem_union.mp hs with h | h
  · exact base _ h
  · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact (gamma 1).inv_mem (base _ ht)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Filter

/-- The alphabet size in Section 8.1. -/
noncomputable def alphabet (α : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (3*α)⌉₊

/-- The number of full product labels. -/
noncomputable def labelCount (α : ℝ) (a n : ℕ) : ℕ := (alphabet α n)^a

end Cube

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

variable {w : ℕ} {S : Type*}

/-- Signed value of the RAM on its true shared memory up to the charged cutoff. -/
noncomputable def nativeValue (M : MachineInput w S) (ticks burst privateClock : ℕ) : ℤ :=
  letI := Fintype.ofFinite (NativePath M ticks burst privateClock)
  ∑ p : NativePath M ticks burst privateClock, pathWeight p.val

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckProductRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A generator in one surface factor, acting trivially on all others. -/
def productStep (q l : ℕ) (letter : Fin q × gamma 1) : Fin q → Deck l :=
  fun i => if i = letter.1 then (letter.2 : Deck l) else 1

end Cover

end BorderVNP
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

/-- Intermediate teams available for a transmission between two endpoints. -/
def pool (u w : Fin R) : Finset (Fin R) := (univ.erase u).erase w

/-- Removing the two distinct endpoints leaves exactly `R - 2` relays. -/
theorem pool_card {u w : Fin R} (h : u ≠ w) :
    (pool u w).card = R - 2 := by
  have hw : w ∈ (univ : Finset (Fin R)).erase u := by simp [h.symm]
  simp only [pool, card_erase_of_mem hw, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  omega

/-- Team used for transmission number `j` in a pair's list, in increasing
team-number order with both endpoints omitted. -/
def relay (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) : Fin R :=
  (pool u w).orderEmbOfFin (pool_card h) ⟨j % (R - 2), Nat.mod_lt _ (by omega)⟩

/-- Every routed bit goes through a third team. -/
theorem relay_ne_endpoints (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    relay hR h j ≠ u ∧ relay hR h j ≠ w := by
  have hm : relay hR h j ∈ pool u w := (pool u w).orderEmbOfFin_mem _ _
  simpa [pool, and_comm] using hm

/-- Ordinals of the bits from an endpoint pair passing through relay `v`. -/
def pairBits (hR : 2 < R) (u w v : Fin R) (width : ℕ) : Finset ℕ :=
  if h : u ≠ w then (range width).filter (fun j ↦ relay hR h j = v) else ∅

/-- How many of the bits from a given endpoint pair pass through `v`. -/
def pairLoad (hR : 2 < R) (u w v : Fin R) (width : ℕ) : ℕ :=
  (pairBits hR u w v width).card

/-- The width of the unordered demand list, indexed in increasing endpoint
order. Co-located transmissions use no physical link. -/
def demand (width : Fin R → Fin R → ℕ) (u w : Fin R) : ℕ :=
  if u = w then 0 else width (min u w) (max u w)

/-- Load on the block joining `u` and `v` due to transmissions for which `u`
is an endpoint and `v` is the relay. -/
def legLoad (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) : ℕ :=
  ∑ w, pairLoad hR u w v (demand width u w)

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped RealInnerProductSpace

variable {s D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit direction from the origin toward the selected terminals. -/
noncomputable def junctionDirection (u : Fin s → E) : E :=
  (Real.sqrt s)⁻¹ • ∑ i, u i

/-- Total wire length after the selected junction moves. The first term counts the unchanged
terminal wires. The last term counts the moved bridges and the single rank index. -/
noncomputable def displacedCost (D : ℕ) (u : Fin s → E) (m b rankWidth t : ℝ) : ℝ :=
  ((2 * (D : ℝ) - s) * m) + m * ∑ i, dist (u i) (t • junctionDirection u) +
    (m * b + rankWidth) * dist (t • junctionDirection u) 0

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- Width of a single antipodal wire at input length `n`. -/
noncomputable def width (c₁ : ℝ) (n : ℕ) : ℕ := ⌊c₁ * Real.logb 2 n⌋₊

end Crossing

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

/-- The ordinal positions in the `u` to `v` block with `u` an endpoint of
the demand and `v` its intermediate team. -/
abbrev Hop (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :=
  (w : Fin R) × ↥(pairBits hR u w v (demand width u w))

variable {Header Pad : Type*}

/-- A physical assignment with one header per unordered block, one bit in
each used hop position, and one bit in each remaining padding position. -/
structure Messages (hR : 2 < R) (width : Fin R → Fin R → ℕ) (Header Pad : Type*) where
  /-- Broadcast prefix on each physical team block. -/
  broadcast : Block R → Header
  /-- One physical value per used leg of a routed transmission. -/
  hop : (u v : Fin R) → Hop hR width u v → Bool
  /-- Remaining physical bits, checked against zero. -/
  padding : Pad → Bool

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverSiteRounding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped ENNReal

/-- There is one finite list of allowed site moves for every cover level. It covers
rounding of all pairs at distance at most a fixed radius. -/
theorem finite_rounding_moves (h : ℝ) : ∃ (R : ℝ) (M : Finset (gamma 1)), 0 ≤ R ∧
    (∀ a ∈ M, dist I (gammaSL 1 a • I) ≤ 2*R+h) ∧
    ∀ d (x y : Surface (d+1)), dist x y ≤ h →
      ∃ a ∈ M, surfaceAddress d y = surfaceAddress d x * (a : Deck (d+1)) := by
  classical
  obtain ⟨R,hR,hbound⟩ := dirichlet_bounded 1
  let B := Metric.closedBall I (2*R+h)
  let hm := finite_sites 1 (ProperSpace.isCompact_closedBall I (2*R+h))
  refine ⟨R,hm.toFinset,hR,?_,?_⟩
  · intro a ha
    rw [dist_comm]
    exact hm.mem_toFinset.mp ha
  · rintro d ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+1) x y
    let w := gammaSL (d+1) u • y
    let b := Frame.toBaseTile x
    let c := Frame.toBaseTile w
    have hw : projectPoint (d+1) y = projectPoint (d+1) w := Quotient.sound ⟨u,rfl⟩
    have hb : dist (gammaSL 1 b • x) I ≤ R := hbound (Frame.toBaseTile_mem x).1
    have hc : dist (gammaSL 1 c • w) I ≤ R := hbound (Frame.toBaseTile_mem w).1
    have he : dist (gammaSL 1 b • w) (gammaSL 1 b • x) ≤ h := by
      rw [dist_smul,dist_comm]
      exact hu ▸ hxy
    refine ⟨b*c⁻¹,hm.mem_toFinset.mpr ?_,?_⟩
    · change dist (gammaSL 1 (b*c⁻¹) • I) I ≤ 2*R+h
      have e : dist (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) ≤ R := by
        rw [map_mul,map_inv,mul_smul,dist_smul,← dist_smul (gammaSL 1 c),smul_inv_smul,dist_comm]
        exact hc
      linarith [dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) (gammaSL 1 b • x),
        dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • x) I]
    · change surfaceAddress d (projectPoint (d+1) y) = _
      rw [hw]
      change ((c⁻¹ : gamma 1) : Deck (d+1)) =
        ((b⁻¹ : gamma 1) : Deck (d+1)) * ((b*c⁻¹ : gamma 1) : Deck (d+1))
      rw [← QuotientGroup.mk_mul]; simp

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCells
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell)
variable (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Cross-cell cables have both of their ends in the public directory. -/
abbrev CrossingEdge := {e : N.Edge // cell (N.src e) ≠ cell (N.dst e)}

/-- A private cable lives in exactly one local box. -/
abbrev InsideEdge (c : Cell) := {e : N.Edge // cell (N.src e) = c ∧ cell (N.dst e) = c}

/-- Replace the fine sites by their cells, leaving just cross-cell cables exposed. -/
abbrev cellNetwork : Network D P bits where
  Site := Cell
  Edge := N.CrossingEdge cell
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := cell (N.src e.val)
  dst e := cell (N.dst e.val)
  width e := N.width e.val
  attach p := cell (N.attach p)
  position c := (position c).val
  in_ball c := (position c).property

/-- The bit assignments private to a particular cell. -/
abbrev InsideAssignment (c : Cell) := ∀ e : N.InsideEdge cell c, Fin (N.width e.val) → Bool

variable {R : Type*} [CommSemiring R]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCellEntries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

/-- A rejected local assignment or two additive counter vectors. Multiplication
combines independently computed records and propagates failure. -/
abbrev Entry (Param Gadget : Type*) :=
  WithZero (Multiplicative ((Param →₀ ℕ) × (Gadget →₀ ℕ)))

variable {Param Gadget E : Type*} [CommSemiring E]

/-- Encode one passing local tally. -/
def passed (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) : Entry Param Gadget :=
  (Multiplicative.ofAdd (μ, δ) : Multiplicative ((Param →₀ ℕ) × (Gadget →₀ ℕ)))

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Q : Type} [Fintype Q] (source target : Q → N.Site) (H : ℕ)

/-- The public directory has one equal-width cable for each directed host channel.
External ports and site positions keep the numbering of the cell network. -/
abbrev uniformGrid : Network D P bits where
  Site := N.Site
  Edge := Q
  finiteSite := N.finiteSite
  finiteEdge := inferInstance
  src := source
  dst := target
  width := fun _ => H
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A private assignment of fine wires to public channels. Each fine wire uses a
channel with precisely its endpoints, and the full bit load fits on the public cable. -/
structure ChannelPacking where
  /-- Which public cable carries a fine wire. -/
  channel : N.Edge → Q
  /-- The fine source is the initial public endpoint. -/
  src_eq : ∀ e, source (channel e) = N.src e
  /-- The fine target is the terminal public endpoint. -/
  dst_eq : ∀ e, target (channel e) = N.dst e
  /-- A channel can accommodate all its bits, counting every wire at its own width. -/
  load_le : ∀ q, (∑ e : {e : N.Edge // channel e = q}, N.width e.val) ≤ H

variable {N source target H}

namespace ChannelPacking

variable (c : N.ChannelPacking source target H)

abbrev WireBit := (e : N.Edge) × Fin (N.width e)
abbrev FiberBit (q : Q) := {p : WireBit (N := N) // c.channel p.1 = q}

def bitsEquiv (q : Q) : c.FiberBit q ≃
    ((e : {e : N.Edge // c.channel e = q}) × Fin (N.width e.val)) where
  toFun p := ⟨⟨p.val.1, p.property⟩, p.val.2⟩
  invFun p := ⟨⟨p.1.val, p.2⟩, p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def slot (q : Q) : c.FiberBit q ↪ Fin H :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    rw [Fintype.card_congr (c.bitsEquiv q), Fintype.card_sigma]
    simpa using c.load_le q))

/-- Each original bit receives a distinct public address on its own directed channel. -/
noncomputable def address : ((e : N.Edge) × Fin (N.width e)) ↪ Q × Fin H :=
  ((Equiv.sigmaFiberEquiv (fun p : WireBit (N := N) => c.channel p.1)).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl Q) c.slot)).trans
      (Equiv.sigmaEquivProd Q (Fin H)).toEmbedding

variable {R : Type*} [CommSemiring R]

end ChannelPacking

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BitVolume
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Volume of a network with one bit on every cable and every external port. -/
def bitVolume (N : Network D P bits) : ℕ :=
  Fintype.card N.Site + Fintype.card N.Edge + Fintype.card P

open scoped Classical in
/-- Degree counts incidences, even if the two ends of a cable have the same site. -/
noncomputable def bitDegree (N : Network D P bits) (v : N.Site) : ℕ :=
  (Finset.univ.filter (fun e : P ⊕ N.Edge × Bool =>
    Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1) e = v)).card

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellSlabs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellSlabs

open scoped Classical BigOperators

variable {A : Type*} [Fintype A] (row : A ↪ ℕ) (width : A → ℕ)

/-- Bit address at which a row starts in its owning cell's slab. -/
noncomputable def start (a : A) : ℕ := ∑ t, if row t < row a then width t else 0

theorem end_eq (a : A) :
    start row width a + width a = ∑ t, if row t ≤ row a then width t else 0 := by
  rw [start, ← show (∑ t : A, if t = a then width t else 0) = width a by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t = a
  · subst t
    simp
  · have hn := row.injective.ne h
    rcases lt_or_gt_of_ne hn with hlt | hgt <;> simp [*,lt_asymm,le_of_lt,not_le_of_gt]

/-- The closed upper endpoint of every row fits, even when the row is empty. -/
theorem end_le_capacity (a : A) : start row width a + width a ≤ ∑ t, width t := by
  rw [end_eq]
  exact Finset.sum_le_sum fun t _ => by split <;> simp

theorem end_le_start {a b : A} (h : row a < row b) :
    start row width a + width a ≤ start row width b := by
  rw [end_eq, start]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : row t ≤ row a
  · simp [ht,ht.trans_lt h]
  · simp [ht]

/-- Row-major interval packing is bijective on all and only the live bits. -/
noncomputable def ordinal : (Σ a, Fin (width a)) ≃ Fin (∑ t, width t) :=
  let f (x : Σ a, Fin (width a)) : Fin (∑ t, width t) :=
    ⟨start row width x.1 + x.2.val,
      (Nat.add_lt_add_left x.2.isLt _).trans_le (end_le_capacity row width x.1)⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨by
    rintro ⟨a,i⟩ ⟨b,j⟩ eqn
    have he : start row width a + i.val = start row width b + j.val := congrArg Fin.val eqn
    rcases lt_trichotomy (row a) (row b) with h | h | h
    · have := end_le_start row width h
      have := i.isLt
      omega
    · obtain rfl := row.injective h
      obtain rfl := Fin.ext (Nat.add_left_cancel he)
      rfl
    · have := end_le_start row width h
      have := j.isLt
      omega, by simp⟩)

/-- Read a compact vector as the tuple of words stored in its physical rows. -/
noncomputable def words : (Fin (∑ t, width t) → Bool) ≃ (∀ t, Fin (width t) → Bool) :=
  ((Equiv.arrowCongr (ordinal row width).symm (Equiv.refl Bool)).trans (Equiv.piCurry (fun _ _ => Bool)))

end Packing.CellSlabs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Half-open intersection of the field starting at `start` with one block. The first
coordinate is the absolute start, and the second is the number of occupied bits. -/
def slice (start len block step : ℕ) : ℕ × ℕ :=
  let left := (start / block + step) * block
  let beginAt := max start left
  (beginAt, min (start + len) (left + block) - beginAt)

/-- Seven public words consumed by the routing table builder. -/
structure Row where
  /-- Team supplying the live value. -/
  team : ℕ
  /-- Processor within that team. -/
  processor : ℕ
  /-- Zero for a literal, one for an additional pinned field. -/
  field : ℕ
  /-- First bit within the source field. -/
  offset : ℕ
  /-- Final cell receiving the data. -/
  cell : ℕ
  /-- First receiving slot within the chosen cell's bank. -/
  slot : ℕ
  /-- Number of consecutive bits copied. -/
  width : ℕ
  deriving DecidableEq

/-- Consecutive initial slots between the starts of successive processors' literal fields. -/
def Layout.stride (d : Layout) : ℕ := d.fields*d.literal + (d.teams-1)*d.link

/-- Padded descriptions are enumerated by bundle, site, and then tail piece. -/
def Layout.privateRow (d : Layout) (placed : ℕ → ℕ × ℕ) (j step : ℕ) : Row :=
  let tail := d.literal/2
  let start := j*d.description
  let p := slice start d.description tail step
  let processor := start/tail + step
  ⟨processor/d.processors, processor%d.processors, 0,
    d.literal-tail + (p.1-processor*tail), (placed j).1, (placed j).2+(p.1-start), p.2⟩

/-- Live deliveries are enumerated by team, processor, field and intersected site block.
The slot within the cell's bank advances by the bit's offset inside that site block. -/
def Layout.liveRow (d : Layout) (placed : ℕ → ℕ × ℕ) (team proc field step : ℕ) : Row :=
  let start := proc*d.stride + field*(d.literal+(d.teams-1)*d.link)
  let p := slice start d.literal d.block step
  let site := start/d.block + step
  let dest := placed (team*d.sites + site)
  ⟨team, proc, field, p.1-start, dest.1, dest.2+(p.1-site*d.block), p.2⟩

/-- Row-major candidate counts. Empty intersections are omitted by the writer. -/
def Layout.candidates (d : Layout) : ℕ :=
  2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2)

/-- Decode one candidate in directory order. The private placements are indexed by
bottom bundle and site and the live placements by team and initial site. -/
def Layout.row (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) (i : ℕ) : Row :=
  if i < 2*d.entries then d.privateRow privatePlace (i/2) (i%2)
  else
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let slot := j/k
    let proc := slot/d.fields
    d.liveRow livePlace (proc/d.processors) (proc%d.processors) (slot%d.fields) (j%k)

/-- Reading the actual rows in order visits exactly the positive intersections. -/
def Layout.directory (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) : List Row :=
  ((List.range d.candidates).map (d.row privatePlace livePlace)).filter (fun r => 0 < r.width)

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CayleyPaths

open SimpleGraph
open scoped Classical
variable {G J : Type} [Group G] (step : J → G)
variable (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)

/-- Cayley adjacency, dropping loops while keeping all nontrivial directed neighbor steps. -/
def graph : SimpleGraph G where
  Adj x y := x ≠ y ∧ ∃ j, x * step j = y
  symm := by
    constructor
    rintro x y ⟨hne,j,rfl⟩
    obtain ⟨k,hk⟩ := invStep j
    exact ⟨hne.symm,k,by simp [hk]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable (path : ∀ u : G, (graph step invStep).Path 1 u)

end Packing.CayleyPaths

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInitialLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

/-- The integral public block length for storing `count` items over `sites` cells. -/
def blockWidth (count sites : ℕ) : ℕ := count ⌈/⌉ sites

theorem le_total_width {sites : ℕ} (hs : 0 < sites) (count : ℕ) :
    count ≤ sites * blockWidth count sites := (ceilDiv_le_iff_le_mul hs).mp le_rfl

/-- The row-major address of a leaf. In the linear input order, the site changes only after a
whole block of width `⌈leaves / sites⌉` has been consumed. -/
def leafSlot {sites : ℕ} (hs : 0 < sites) (leaves : ℕ) :
    Fin leaves ↪ Fin sites × Fin (blockWidth leaves sites) :=
  (Fin.castLEEmb (le_total_width hs leaves)).trans finProdFinEquiv.symm.toEmbedding

/-- Internal vertices cycle through the sites before taking a second slot in any site. -/
def internalSlot {sites : ℕ} (hs : 0 < sites) (other : ℕ) :
    Fin other ↪ Fin sites × Fin (blockWidth other sites) :=
  ((Fin.castLEEmb ((le_total_width hs other).trans_eq (Nat.mul_comm ..))).trans
    finProdFinEquiv.symm.toEmbedding).trans (Equiv.prodComm _ _).toEmbedding

/-- The full address distinguishes a leaf from an internal vertex even if their local slot
numbers coincide. -/
def initialAddress {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) :
    (Fin leaves ⊕ Fin other) ↪ Fin sites × (Fin (blockWidth leaves sites) ⊕ Fin (blockWidth other sites)) where
  toFun
    | .inl i => ((leafSlot hs leaves i).1, .inl (leafSlot hs leaves i).2)
    | .inr j => ((internalSlot hs other j).1, .inr (internalSlot hs other j).2)
  inj' := by
    rintro (i | i) (j | j) h <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false] at h
    · exact congrArg Sum.inl ((leafSlot hs leaves).injective (Prod.ext h.1 h.2))
    · exact congrArg Sum.inr ((internalSlot hs other).injective (Prod.ext h.1 h.2))

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedScanSpec
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

/-- The width of the current row is included in the run total. -/
theorem width_le_total (key width : ℕ → ℕ) (j : ℕ) : width j ≤ segmentTotal key width j := by
  cases j with
  | zero => rfl
  | succ j => exact Nat.le_add_right _ _

/-- On sorted keys the run total is the sum over all earlier rows with the current key,
including the current row. Sorting is required only on the prefix being inspected. -/
theorem total_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j = ∑ i ∈ Finset.range (j+1), if key i = key j then width i else 0 := by
  induction j with
  | zero => simp [segmentTotal]
  | succ j ih =>
    rw [segmentTotal, Finset.sum_range_succ, ite_eq_left rfl]
    by_cases he : key (j+1) = key j
    · rw [ite_eq_left he, he, ih (fun i l hil hlj => sorted i l hil (by omega)), Nat.add_comm]
    · rw [ite_eq_right he, Nat.add_zero, Finset.sum_eq_zero, Nat.zero_add]
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs := sorted i j hi' (Nat.le_succ _)
      have ht := sorted j (j+1) (Nat.le_succ _) le_rfl
      exact ite_eq_right (by omega)

/-- Exclusive offset of a row inside the sorted bucket with its key. -/
theorem total_sub_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j - width j = ∑ i ∈ Finset.range j, if key i = key j then width i else 0 := by
  rw [total_eq_sum key width j sorted, Finset.sum_range_succ, ite_eq_left rfl, Nat.add_sub_cancel]

end PackedScan

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

/-- Reordering records cannot affect their per-address total. -/
theorem bucket_perm {N : ℕ} (key weight : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (a : ℕ) :
    bucket (key ∘ π) (weight ∘ π) a = bucket key weight a :=
  Equiv.sum_comp π (fun u => if key u = a then weight u else 0)

/-- Sort-key order implies address order, since the low tag is a single bit. -/
theorem key_mono {N : ℕ} (key : Fin N → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i => 2*key i + (tag i).toNat) : Monotone key := by
  intro i j hij
  have h := sorted hij
  change 2*key i + (tag i).toNat ≤ 2*key j + (tag j).toNat at h
  cases hi : tag i <;> cases hj : tag j <;> simp [hi, hj] at h <;> omega

/-- Sorted nonnegative prefix sums cannot exceed the full bin. -/
theorem segment_le_bucket {N : ℕ} (key weight : ℕ → ℕ)
    (sorted : Monotone fun i : Fin N => key i.val) (j : Fin N) :
    PackedScan.segmentTotal key weight j.val ≤ bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => sorted
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)

/-- All same-key sources occur by the time the scan reaches a query. Later queries
have zero weight. Thus a single prefix scan supplies all repeated reads. -/
theorem segment_eq_bucket {N : ℕ} (key weight : ℕ → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i : Fin N => 2*key i.val + (tag i).toNat)
    (query_zero : ∀ i, tag i = true → weight i.val = 0)
    (j : Fin N) (hj : tag j = true) :
    PackedScan.segmentTotal key weight j.val = bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  have hs := key_mono (fun i : Fin N => key i.val) tag sorted
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => hs
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i hi hbefore
  by_cases he : key i = key j.val
  · rw [ite_eq_left he]
    let l : Fin N := ⟨i, Finset.mem_range.mp hi⟩
    have hlj : j ≤ l := by
      change j.val ≤ i
      have := Finset.mem_range.not.mp hbefore
      omega
    have h := sorted hlj
    change 2 * key j.val + (tag j).toNat ≤ 2 * key i + (tag l).toNat at h
    rw [he, hj, Bool.toNat_true] at h
    apply query_zero l
    cases hc : tag l
    · simp [hc] at h
    · rfl
  · exact ite_eq_right he

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrammarLabels
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {V H R : Type*} {n m : ℕ}

variable [Fintype V] [Fintype H]

/-- The integer coefficient query `Bₓ` of (8.1). At the start state the layer has
value `m - 1`, and the queried polynomial has degree `m` in the paired variables. -/
noncomputable def labelQuery (d : Fin n) (h : H) (x : Fin m → Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) H n) ℤ :=
  ((universalGrammar (Fin m × Bool) H n).eval d h).coeff (pairedExponent x)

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

theorem runs_ofCode [DecidableEq K] {code : StackCode K Q} {entry done : Q}
    {t : ℕ} {s out : Stacks K} (hentry : entry ≠ done) (hdone : (code done).returns = true)
    (run : StackRuns code t entry s done out) : (ofCode code entry done).Runs t s out := by
  let labels (q : Q) : Option Q := if q = done then none else some q
  let target := (ofCode code entry done).standalone
  have hc (q : Q) (hq : (code q).returns = false) : target (labels q) = (code q).rename id labels := by
    have hne : q ≠ done := fun h => by subst q; exact Bool.noConfusion (hdone.symm.trans hq)
    simp [target, standalone, close, ofCode, labels, hne]
  have hi (st : Stacks K) : installStacks id s st = st := by
    funext k
    exact installStacks_at Function.injective_id s st k
  change StackRuns target t (some entry) s none out
  simpa only [labels, ite_eq_right hentry, ite_eq_left rfl, hi] using
    run.lift id Function.injective_id labels s hc

end RAMTape.Routine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing

attribute [instance] ProfileSum.finite

/-- Build the dependent history index through every epoch, retaining the final pack at each leaf. -/
def packHistory {Pack : ℕ → Type*} {K : ℕ} (bottom : Pack 0)
    (epoch : ∀ t, (Fin K → Pack t) → ProfileSum (Pack (t + 1))) :
    (t : ℕ) → ProfileSum (Pack t)
  | 0 => ⟨PUnit, inferInstance, fun _ => bottom⟩
  | t+1 => combineProfiles (fun _ => packHistory bottom epoch t) (epoch t)

section Contraction

variable {R : Type*} [CommSemiring R] {P : Type} {bits : P → ℕ} {D b K : ℕ}
variable (original : ValuedPack R D bits)
variable (epoch : ∀ t, (Fin K → ValuedPack R D (packWidth bits b K t)) →
  ProfileSum (ValuedPack R D (packWidth bits b K (t+1))))

end Contraction

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Function
open scoped Classical BigOperators

variable {D m n s : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

/-- Cross-cell wires having an endpoint in this cell. -/
abbrev Boundary := {e : N.CrossingEdge cell // cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}

/-- Supplied words consist of crossing cables and attached argument ports. -/
abbrev Supplied := Boundary N cell c ⊕ {p : P // cell (N.attach p) = c}

/-- Live width of each supplied word. -/
def suppliedWidth : Supplied N cell c → ℕ := Sum.elim (fun e => N.width e.val.val) (fun p => bits p.val)

/-- Compact size of the guessed wire block. Each loop is counted once. -/
noncomputable def guessedSize : ℕ := ∑ e : N.InsideEdge cell c, N.width e.val

/-- Compact size of the supplied argument block. -/
noncomputable def suppliedSize [Fintype P] : ℕ := ∑ u : Supplied N cell c, suppliedWidth N cell c u

/-- Compact size of the private per-site staging storage for this cell. -/
noncomputable def siteSize (aux : N.Site → ℕ) : ℕ := ∑ v : {v : N.Site // cell v = c}, aux v.val

variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Internal cables use their original sparse public cable number. -/
def guessedRow : N.InsideEdge cell c ↪ ℕ :=
  ((Embedding.subtype _).trans edgeID).trans Fin.valEmbedding

noncomputable def endRow : Boundary N cell c ↪ Fin m ⊕ Fin m where
  toFun e := if cell (N.src e.val.val) = c then .inl (edgeID e.val.val) else .inr (edgeID e.val.val)
  inj' := by
    intro e f eqn
    apply Subtype.ext
    apply Subtype.ext
    apply edgeID.injective
    have h := congrArg (Sum.elim id id) eqn
    dsimp only at h
    split at h <;> split at h <;> exact h

/-- Supplied rows reserve both endpoint columns and the port column, skipping empty slots. -/
noncomputable def suppliedRow : Supplied N cell c ↪ ℕ :=
  ((((endRow N cell c edgeID).trans finSumFinEquiv.toEmbedding).sumMap
    ((Embedding.subtype _).trans portID)).trans finSumFinEquiv.toEmbedding).trans Fin.valEmbedding

/-- An auxiliary site slab follows the canonical internal words and earlier sites of the cell. -/
noncomputable def siteBase (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) : ℕ :=
  guessedSize N cell c + CellSlabs.start (((Embedding.subtype _).trans siteID).trans Fin.valEmbedding)
    (fun w => aux w.val) v

/-- The private bit vector is equivalent to all the cell's internal cable words. -/
noncomputable def guessedWords : (Fin (guessedSize N cell c) → Bool) ≃ N.InsideAssignment cell c :=
  CellSlabs.words (guessedRow N cell c edgeID) (fun e => N.width e.val)

/-- The supplied bit vector is equivalent to all crossing endpoints and argument ports. -/
noncomputable def suppliedWords [Fintype P] :
    (Fin (suppliedSize N cell c) → Bool) ≃ (∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool) :=
  CellSlabs.words (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)

theorem ends {v : N.Site} (hv : cell v = c) {e : N.Edge} (he : N.src e = v ∨ N.dst e = v)
    (same : cell (N.src e) = cell (N.dst e)) : cell (N.src e) = c ∧ cell (N.dst e) = c := by
  rcases he with h | h
  · exact ⟨h ▸ hv, same.symm.trans (h ▸ hv)⟩
  · exact ⟨same.trans (h ▸ hv), h ▸ hv⟩

theorem incidence {v : N.Site} (hv : cell v = c) {e : N.Edge} (he : N.src e = v ∨ N.dst e = v) :
    cell (N.src e) = c ∨ cell (N.dst e) = c := by
  rcases he with h | h
  · exact Or.inl (h ▸ hv)
  · exact Or.inr (h ▸ hv)

variable [Fintype P]

/-- The position of a supplied bit within the compact external vector. -/
noncomputable def suppliedOrdinal (u : Supplied N cell c) (k : Fin (suppliedWidth N cell c u)) :
    Fin (suppliedSize N cell c) := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) _ ⟨u,k⟩

/-- Address of the same shared wire bit as seen by a fine site inside the cell. -/
noncomputable def wire (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) (k : Fin (N.width e.val)) :
    Fin (guessedSize N cell c) ⊕ Fin (suppliedSize N cell c) :=
  if h : cell (N.src e.val) = cell (N.dst e.val) then
    .inl (CellSlabs.ordinal (guessedRow N cell c edgeID) _ ⟨⟨e.val, ends N cell c v.property e.property h⟩, k⟩)
  else .inr (suppliedOrdinal N cell c edgeID portID
    (.inl ⟨⟨e.val,h⟩, incidence N cell c v.property e.property⟩) k)

/-- The external port word is supplied only to its attached fine site's cell. -/
noncomputable def port (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val})
    (k : Fin (bits p.val)) : Fin (suppliedSize N cell c) :=
  suppliedOrdinal N cell c edgeID portID (.inr ⟨p.val, (congrArg cell p.property).trans v.property⟩) k

variable {R : Type*} [CommSemiring R]

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open TeamScales Filter

theorem epoch_le_logWidth {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) {n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) : (epochs τ n : ℝ) ≤ logWidth r n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hl := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn'
  calc
    _ ≤ τ * Real.logb 2 n := Nat.floor_le (mul_nonneg hτ hl)
    _ ≤ 1 * Real.logb 2 n := mul_le_mul_of_nonneg_right hτ' hl
    _ ≤ Real.logb 2 (2 * (n : ℝ) * r) := by
      rw [one_mul]
      apply (Real.logb_le_logb (by norm_num) (zero_lt_one.trans_le hn') (by positivity)).mpr
      nlinarith
    _ ≤ _ := Nat.le_ceil _

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingCellBox
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse
open scoped Classical BigOperators
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- All individual input lanes of one local table at a given site. -/
abbrev Lane (N : Network D P bits) (v : N.Site) :=
  (Σ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val)) ⊕
  (Σ u : {u : P // N.attach u = v}, Fin (bits u.val))

/-- Recover the two port arguments of a site from its individual lanes. -/
def localRow {Y : Type*} (N : Network D P bits) (id : N.Tables Y) (v : N.Site)
    (bit : Lane N v → Bool) : Y :=
  id v (fun e k => bit (.inl ⟨e,k⟩)) (fun u k => bit (.inr ⟨u,k⟩))

/-- The fixed little-endian row directory for one site. -/
noncomputable def rows {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) : List ℕ :=
  List.ofFn fun k : Fin (2^d) =>
    localRow N id v fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l))

/-- A single sparse gadget factor. The row table and relative bit addresses are
independent of the number of times this one-copy box is invoked. -/
noncomputable def factor {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) : Factor :=
  .gadget (List.ofFn addr) (rows N id v order)

/-- The lanes used by a bank site are read at its own copy ordinal from the
actual bank cable and the forced terminal feeders. -/
def bankLanes {A j : ℕ} (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1) (p : Fin A → ℕ)
    (y : (Profile.network N place hball j p).Assignment) (a : Fin A) (v : (N a).Site)
    (i : Fin (p a)) : Lane (N a) v → Bool
  | .inl ⟨e,k⟩ => Profile.blocks (y (.inr (.inr ⟨a,e.val⟩))) i k
  | .inr ⟨u,k⟩ => Profile.blocks (y (.inr (.inl (a,u.val)))) i k

end Crossing.CellBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputLength
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

theorem write_input (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .input v = lengthStore s v t n := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

theorem write_tmp (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .tmp v = lengthStore s x v n := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

theorem write_size (s : Stacks InputPort) (x t n v : List Bool) :
    Function.update (lengthStore s x t n) .size v = lengthStore s x t v := by
  funext k
  cases k <;> simp [lengthStore, Function.update]

theorem scan_length (s : Stacks InputPort) (x t n : List Bool) :
    StackRuns lengthCode (3 * x.length + 1) .scan (lengthStore s x t n) .restore
      (lengthStore s [] (x.reverse ++ t) (List.replicate x.length true ++ n)) := by
  induction x generalizing t n with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.replicate_succ']
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (b :: t) (true :: n)

theorem restore_input (s : Stacks InputPort) (x t n : List Bool) :
    StackRuns lengthCode (2 * t.length + 1) .restore (lengthStore s x t n) .done
      (lengthStore s (t.reverse ++ x) [] n) := by
  induction t generalizing x with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none]); exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [write_input, write_tmp, write_size, lengthStore, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])
    exact ih (b :: x)

/-- Exactly five stack instructions per input bit and two end tests. With an
empty size stack the output is the unary input length. Every other stack,
including the complete input, agrees with its value on entry. -/
theorem length_runs (s : Stacks InputPort) (ht : s .tmp = []) :
    StackRuns lengthCode (5 * (s .input).length + 2) .scan s .done
      (Function.update s .size (List.replicate (s .input).length true ++ s .size)) := by
  let x := s .input
  let n := List.replicate x.length true ++ s .size
  have hscan := scan_length s x [] (s .size)
  have hrestore := restore_input s [] x.reverse n
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at hscan hrestore
  have hstart : lengthStore s x [] (s .size) = s := by
    funext k
    cases k <;> simp [lengthStore, x, ht]
  have hdone : lengthStore s x [] n = Function.update s .size n := by
    funext k
    cases k <;> simp [lengthStore, Function.update, x, ht]
  have h := hscan.trans hrestore
  rw [hstart, hdone, show 3 * x.length + 1 + (2 * x.length + 1) = 5 * x.length + 2 by omega] at h
  exact h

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

theorem FiniteRoutine.runs_onPorts [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) (base : Stacks L) {t : ℕ} {s out : Stacks K}
    (h : r.Runs t s out) :
    (r.onPorts ports).Runs t (installStacks ports base s) (installStacks ports base out) := by
  have hh (q : Option r.State) (_ : (r.body.standalone q).returns = false) :
      (r.onPorts ports).body.standalone (id q) = (r.body.standalone q).rename ports id := by
    cases q <;> rfl
  exact h.lift ports hp id base hh

theorem installStacks_frame {ports : K → L} (hp : Function.Injective ports)
    {base target : Stacks L} {small : Stacks K} (hin : ∀ k, target (ports k) = small k)
    (hout : ∀ l, (∀ k, ports k ≠ l) → target l = base l) : installStacks ports base small = target := by
  funext l
  by_cases h : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := h
    exact (installStacks_at hp base small k).trans (hin k).symm
  · exact (installStacks_outside base small (not_exists.mp h)).trans (hout l (not_exists.mp h)).symm

theorem FiniteRoutine.runs_onPorts_framed [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : r.Runs t small out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (r.onPorts ports).Runs t s u := by
  have hrun := r.runs_onPorts hp s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingCellProfileBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
open scoped Classical
variable {R : Type*} [Fintype R]

/-- Rectangular slices addressed by sparse ports. -/
structure BankLayout (R : Type*) where
  /-- Number of blocks on each slice. -/
  copies : R → ℕ
  /-- Number of bits in each block. -/
  lanes : R → ℕ

/-- A fixed row stride containing every slice of the bank. -/
def BankLayout.stride (L : BankLayout R) := ∑ r, L.copies r * L.lanes r

/-- Explicit strided port for one slice. -/
noncomputable def BankLayout.port (L : BankLayout R) (r : R) : Port :=
  ⟨(Fintype.equivFin R r).val * L.stride, L.lanes r, 1⟩

variable {A j b : ℕ}

/-- Terminal rows for the selector, original input, and each compact feeder, respectively. -/
def terminalLayout (j b : ℕ) (p : Fin A → ℕ) : BankLayout (Unit ⊕ Unit ⊕ Fin A) where
  copies := Sum.elim (fun _ => j) (Sum.elim (fun _ => j) p)
  lanes := Sum.elim (fun _ => Nat.clog 2 A) (fun _ => b)

/-- With a genuine histogram the allocated row stride is linear in multiplicity.
It includes the selector, all original slots, and all compact term slots. -/
theorem terminalStride (j b : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (terminalLayout j b p).stride = j * (Nat.clog 2 A + 2 * b) := by
  unfold BankLayout.stride
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  change j * Nat.clog 2 A + (j * b + ∑ a, p a * b) = _
  rw [← Finset.sum_mul, hp]
  ring

variable {P : Type} [Fintype P]

/-- The origin has one row of selector blocks per spoke. -/
def originLayout (P : Type) (j A : ℕ) : BankLayout P where
  copies := fun _ => j
  lanes := fun _ => Nat.clog 2 A

/-- Only the fixed number of terminal selector bundles enters the origin stride. -/
theorem originStride (j A : ℕ) : (originLayout P j A).stride =
    Fintype.card P * (j * Nat.clog 2 A) := by
  simp [originLayout, BankLayout.stride]

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPadding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- Occupied prefix of a row of the profile layout. -/
def active (r : R) : ℕ := L.copies r * L.lanes r

/-- Linear bit position in a reserved row. -/
noncomputable def address (r : R) (k : ℕ) : ℕ := (Fintype.equivFin R r).val * L.stride + k

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open CellSparse Crossing Crossing.CellBox
open scoped Classical

/-- One-copy lane order in the staged private box. -/
noncomputable def laneOrder {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Lane N v ≃ Fin (∑ r, widths N v r) :=
  ((Equiv.sumSigmaDistrib (fun r : Bundle N v => Fin (bundleWidth N v r))).symm.trans
    (Equiv.sigmaCongrLeft' (Fintype.equivFin (Bundle N v)))).trans finSigmaFinEquiv

variable {n : ℕ} (w : Fin n → ℕ)

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridDeck
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open BorderVNP.Cover

/-- Right multiplication by one fixed letter in one coordinate of the product host. -/
noncomputable def step (q l : ℕ) (a : Direction q) : Fin q → Deck l :=
  productStep q l (a.1, ⟨a.2.val,routingGenerators_mem _ a.2.property⟩)

/-- The same public alphabet supplies the reverse of every step. -/
theorem inverse_letter (q l : ℕ) (j : Direction q) :
    ∃ k, step q l k = (step q l j)⁻¹ := by
  refine ⟨(j.1,⟨j.2.val⁻¹,routingGenerators_inv _ j.2.property⟩),?_⟩
  funext i
  by_cases hi : i = j.1 <;> simp [step,productStep,hi]
  exact QuotientGroup.mk_inv ((gamma l).subgroupOf (gamma 1)) (⟨j.2.val,routingGenerators_mem _ j.2.property⟩ : gamma 1)

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalOriginalRowTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Shortening Adaptive

variable {k b D : ℕ} {A : ℕ → Type*} {P : Type} {bits : P → ℕ}
    (S : System k b A)
    (layout : ∀ n, A n → Network D (Port k P n) (width bits k n))
    (cap : ℕ → ℕ) (offset : ℕ → Fin k → ℕ)

/-- The actual sparse rows produced by one attained histogram. Original
child ports keep their rows inside the child's public rectangle. -/
structure Step where
  /-- Build the successor embedding from the incoming physical site rows. -/
  emit : ∀ n (hn : n < b) (c : Fin k → A n)
    (_ : ∀ j, (layout n (c j)).Site ↪ Fin (cap n)) (q : (S.choose n hn c).Index),
    (layout (n+1) ((S.choose n hn c).term q)).Site ↪ Fin (cap (n+1))
  /-- Read the numeric row of the physical successor at an original child port. -/
  atPort : ∀ n hn c ids q (j : Fin k) (p : Port k P n),
    (emit n hn c ids q ((layout (n+1) ((S.choose n hn c).term q)).attach (j,p))).val =
      offset n j + (ids j ((layout n (c j)).attach p)).val

variable {S layout cap offset}
variable (step : Step S layout cap offset)

/-- Public offsets of the digits of a leaf number. Only the padded level
capacities and the row-major leaf ordinal enter this function. -/
def flatOffset (offset : ℕ → Fin k → ℕ) : (n : ℕ) → Fin (k^n) → ℕ
  | 0, _ => 0
  | n+1, u =>
    let d := (copyIndex k n).symm u
    offset n d.1 + flatOffset offset n d.2

variable (S) (read : ∀ n, A n → Port k P n → ℕ) (offset)
    (next : ∀ n (hn : n < b) c (q : (S.choose n hn c).Index) j p,
      read (n+1) ((S.choose n hn c).term q) (j,p) = offset n j + read n (c j) p)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervalsNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J)

/-- The pieces of a cable have its original total width. -/
theorem sum_bands_width (e : N.Edge) : ∑ j, (N.bands label).width (e,j) = N.width e := by
  simpa using Fintype.card_congr (N.bandIndex label e)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeInputRoutines
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

theorem lengthRoutine_runs (s : Stacks InputPort) (ht : s .tmp = []) :
    lengthRoutine.Runs (5*(s .input).length+2) s
      (Function.update s .size (List.replicate (s .input).length true ++ s .size)) :=
  Routine.runs_ofCode (by decide) rfl (length_runs s ht)

end RAMTape.InputReader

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

/-- The concrete universal-machine program that simulates the indexed stack code. -/
noncomputable abbrev program (code : StackCode (Fin (k+1)) Q) (start : Q) : UniversalMachine.Program :=
  compile (.ready start) (rows code)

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

variable [Fintype Q]

noncomputable abbrev physical (code : StackCode (Fin k) Q) (neg : Q → Bool) (start : Q)
    (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) : ℤ :=
  TeamTape.value (.ready start) (rows code) (phaseNegative neg) ticks (.ready q)
    (tapeList (packed s)) (tapeList [])

end TeamStack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedIntervals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- The population counts all and only the widths of the bin's old cables. -/
theorem count_eq_sum (a : A) : count N bin a = ∑ e, if bin e = some a then N.width e else 0 := by
  unfold count BinBits
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun e => bin e = some a) _ (fun e => by simp) N.width]

attribute [local instance] cableOrder

variable [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptorRanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- Equivalent formula on the complete descriptor list, masking other bins. -/
theorem cableOffset_eq_sum (a : A) (e : N.Edge) :
    cableOffset N bin a e = ∑ c, if bin c = some a ∧ cableName N c < cableName N e
      then N.width c else 0 := by
  unfold cableOffset
  rw [← Finset.sum_subtype (p := fun c => bin c = some a) (Finset.univ.filter (fun c => bin c = some a)) (fun c => by simp)
    (fun c => if cableName N c < cableName N e then N.width c else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> grind

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBox
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse
open scoped Classical

variable {D m j : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Tag an actual table read with its position in the full gadget directory. -/
def ids (position : e.Entry → ℕ) (a : Fin e.count) : (e.net a).Tables ℕ :=
  fun v z x => position ⟨a,v,z,x⟩

variable (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- One-copy private factor with a fixed position ID for every possible bit row. -/
noncomputable def tableFactor : Factor :=
  factor (e.net a) (ids e position a) v (laneOrder (e.net a) v) Fin.val

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPowerSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {Param Gadget Team E : Type*}

/-- Read back the two counter arrays of a passing factor. On a failed factor
the readback is immaterial and is set to zero. -/
def counters (z : Entry Param Gadget) : (Param →₀ ℕ) × (Gadget →₀ ℕ) :=
  WithZero.recZeroCoe 0 Multiplicative.toAdd z

@[simp] theorem counters_passed (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    counters (passed μ δ) = (μ, δ) := rfl

/-- The original unary positions survive as distinct sites. Outside those
sites no parameter exponent is accumulated, even inside a grouped gadget. -/
structure PowerSites (Team Param Gadget : Type*) (b : ℕ) (N : Network D P bits)
    (tags : N.Tables (Entry Param Gadget)) where
  /-- One physical site per batch, parameter and place in the count word. -/
  site : Team × Param × Fin b ↪ N.Site
  /-- At that site the exponent is zero or the specified power of two. -/
  named : ∀ w z x, (counters (tags (site w) z x)).1 = 0 ∨
    (counters (tags (site w) z x)).1 = Finsupp.single w.2.1 (2 ^ w.2.2.val)
  /-- Every other site is a Boolean or gadget factor with zero parameter tally. -/
  other : ∀ v, v ∉ Set.range site → ∀ z x, (counters (tags v z x)).1 = 0

variable {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
variable (sites : PowerSites Team Param Gadget b N tags)

variable [Fintype Param] [Fintype Team]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSiteFuel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteFuel

open Tally

theorem round_eval (n H w u : ℕ) : round.eval (powered n H w u) = powered n H w (u+1) := by
  funext i
  cases i <;> simp (config := { decide := true }) [round, powered, initial, pow_succ]

theorem power_eval (n H w u : ℕ) : (power u).eval (initial n H w) = powered n H w u := by
  induction u with
  | zero => funext i; cases i <;> simp (config := { decide := true }) [power, powered, initial]
  | succ u ih => change round.eval ((power u).eval _) = _; rw [ih, round_eval]

theorem power_ready (n H w u : ℕ) : (power u).ready (initial n H w) := by
  induction u with
  | zero => trivial
  | succ u ih =>
    simp only [power, Tally.Program.seq_ready, ih, true_and, power_eval]
    simp (config := { decide := true }) [round, powered, initial]

theorem eval_program (n H w u : ℕ) : (program u).eval (initial n H w) = result n H w u := by
  change bounds.eval ((power u).eval (initial n H w)) = _
  rw [power_eval]
  funext i
  cases i <;> simp (config := { decide := true }) [result, bounds, powered, initial, decrement, two_mul]

theorem runs (n H w u : ℕ) : (program u).code.Runs ((program u).work (initial n H w))
    (encode (initial n H w)) (encode (result n H w u)) := by
  apply eval_program n H w u ▸ (program u).spec _
  simp only [program, Tally.Program.seq_ready, power_ready, true_and, power_eval]
  simp (config := { decide := true }) [bounds, powered, initial, decrement]

end RAMTape.SiteFuel

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamNativeNonzeroCongr
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRAM

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ} {S : Type*}

/-- Agreement of the real external actions and of every nonzero return on the
same probed old words and the same choice string. -/
structure Instr.NonzeroAgreement (a b : Instr w S) : Prop where
  /-- The two tables finish a successful computation in the same states. -/
  accepts : a = .accept ↔ b = .accept
  /-- The memory address, write and burst length coincide before the call. -/
  action : a.action = b.action
  /-- Positive and negative local returns have exactly the same successors. -/
  advance : ∀ bits vs next sign, sign ≠ .zero →
    (a.advance bits vs = some (next,sign) ↔ b.advance bits vs = some (next,sign))

end TeamRAM

namespace TeamContraction

open VPVNP TeamRAM
open scoped BigOperators Classical

variable {w : ℕ} {S : Type*}

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochLocalRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {T : Type*}

theorem aggregate_testedWidth {E : Type*} [Fintype E] (weight : E → ℕ) (addr : E → T) (near : Finset T) :
      testedWidth weight (fun x => addr x ∈ near) = ∑ o ∈ near, testedWidth weight (fun x => addr x = o) := by
  classical
  unfold testedWidth
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

/-- Cost on any set of input tiles is the sum of the separate tile costs,
including all retained boxes and both physical cable ends. -/
theorem localRecords_near (N : Network D P bits) (expanded : Bool) (prior payload : N.Site → ℕ)
    (tile : N.Site → T) (near : Finset T) :
    localRecords N expanded prior payload (fun v => tile v ∈ near) =
      ∑ o ∈ near, localRecords N expanded prior payload (fun v => tile v = o) := by
  classical
  simp only [localRecords, sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (aggregate_testedWidth _ tile near) (aggregate_testedWidth _ (fun e => tile (N.src e)) near))
    (aggregate_testedWidth _ (fun e => tile (N.dst e)) near))
    (aggregate_testedWidth _ (fun i => tile (N.attach i)) near)

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridCells
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (H : ℕ)

/-- Load counted at a cell's source ends on the distinct-cell wires. -/
noncomputable def crossingLoad (g : G) : ℕ :=
  ∑ e : N.CrossingEdge cell, if cell (N.src e.val) = g then N.width e.val else 0

/-- Choose a neighbor label privately for each crossing hop. A bound on the outgoing
width at a cell bounds the load of every one of its directed cables. -/
noncomputable def cayleyPacking
    (neighbor : ∀ e : N.CrossingEdge cell, ∃ j, cell (N.src e.val) * step j = cell (N.dst e.val))
    (congestion : ∀ g, N.crossingLoad cell g ≤ H) :
    (N.cellNetwork cell position).ChannelPacking (fun q : G × J => q.1)
      (fun q => q.1 * step q.2) H := by
  let ch (e : N.CrossingEdge cell) : G × J := (cell (N.src e.val), (neighbor e).choose)
  refine ⟨ch, fun _ => rfl, fun e => (neighbor e).choose_spec, fun q => ?_⟩
  have hsum : (∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val) =
      ∑ e : N.CrossingEdge cell, if ch e = q then N.width e.val else 0 := by
    rw [← sum_filter, sum_subtype (p := fun e => ch e = q) _ (fun _ => by simp)]
  apply le_trans (b := ∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val)
  · exact (sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl).le
  rw [hsum]
  apply le_trans _ (congestion q.1)
  apply sum_le_sum
  intro e _
  by_cases he : ch e = q
  · simp [he, show cell (N.src e.val) = q.1 from congrArg Prod.fst he]
  · simp [he]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

/-- The bijective presentation uses the same slot convention as the padded presentation. -/
theorem slotEquiv_apply (number : N.Edge ≃ Fin M) (e : N.Edge) :
    slotEquiv N number e = slot N number.toEmbedding e := rfl

/-- The interval allocator reads exactly the assigned public name. -/
theorem cableName_slot (e : N.Edge) : cableName (layout N rows dummy) (slot N rows e) = (rows e).val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply _)

set_option maxHeartbeats 1000000 in
/-- Re-presenting a pack in stable row order leaves its full tensor unchanged. -/
theorem value_layout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (layout N rows dummy).value (tables N rows dummy T) x = N.value T x := by
  let _ : DecidableEq (layout N rows dummy).Edge := Classical.decEq _
  unfold Network.value
  refine @Fintype.sum_equiv (layout N rows dummy).Assignment N.Assignment R _ _ _
    (assignmentEquiv N rows dummy) (fun a => ∏ v, (layout N rows dummy).read (tables N rows dummy T) a x v)
    (fun a => ∏ v, N.read T a x v) ?_
  exact fun _ => rfl

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDenseNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Comparing dense ranks is exactly comparing the stable sparse row IDs. -/
theorem denseRank_lt (e f : N.Edge) :
    denseRank N rows e < denseRank N rows f ↔ rows e < rows f := by
  let _ := LinearOrder.lift' rows rows.injective
  exact (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.lt_iff_lt

/-- The physical allocator compares cables in public sparse array order. -/
theorem denseName_lt (e f : N.Edge) :
    cableName (denseLayout N rows) (denseSlot N rows e) <
      cableName (denseLayout N rows) (denseSlot N rows f) ↔ rows e < rows f := by
  rw [denseSlot,slotEquiv_apply,slotEquiv_apply,cableName_slot,cableName_slot]
  exact denseRank_lt N rows e f

/-- Reordering the real cable records preserves the tensor on every exterior input. -/
theorem value_denseLayout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (denseLayout N rows).value (tables N (denseRank N rows).toEmbedding
      (fun i => N.src ((denseRank N rows).symm i)) T) x = N.value T x :=
  value_layout N _ _ T x

/-- The ordinal at the first bit of a live cable is the sum of preceding equal-bin
widths in the sparse array. Empty reserved rows contribute zero. -/
theorem denseOffset {A : Type} (bin : N.Edge → Option A) (a : A) (e : N.Edge) :
    cableOffset (denseLayout N rows) (bin ∘ (denseSlot N rows).symm) a (denseSlot N rows e) =
      ∑ f, if bin f = some a ∧ rows f < rows e then N.width f else 0 := by
  classical
  rw [cableOffset_eq_sum, ← (denseSlot N rows).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  change (if bin ((denseSlot N rows).symm (denseSlot N rows f)) = some a ∧
      cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)
    then (denseLayout N rows).width (denseSlot N rows f) else 0) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : bin f = some a ∧ rows f < rows e
  · have hh := And.intro h.1 ((denseName_lt N rows f e).mpr h.2)
    rw [ite_eq_left h, ite_eq_left hh]
    exact width_slot N _ _ f
  · have hh : ¬(bin f = some a ∧ cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)) :=
      fun t => h ⟨t.1,(denseName_lt N rows f e).mp t.2⟩
    rw [ite_eq_right h,ite_eq_right hh]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

variable {nSites nEdges nSeeds : ℕ}

omit [NeZero D] in
/-- The rectangular cable capacity grows linearly with the numbers of old records and seeds. -/
theorem edgeCapacity_eq (old seeds : ℕ) : edgeCapacity e old seeds =
    3*(2*D+1)*old + Fintype.card (TemplateEdge e)*seeds := by unfold edgeCapacity; ring

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

theorem filter_sum {A : Type*} [Fintype A] (p : A → Prop) (f : A → ℕ) :
    (∑ t : {t // p t}, f t.val) = ∑ t, if p t then f t else 0 := by
  rw [← sum_filter, sum_subtype (p := p) _ (fun _ => by simp) f]

/-- Summing both endpoint widths counts every internal wire twice and every crossing
endpoint once. All attached port widths occur once. -/
theorem incidence_width :
    guessedSize N cell c + suppliedSize N cell c + guessedSize N cell c =
    testedWidth N.width (fun e => cell (N.src e) = c) +
    testedWidth N.width (fun e => cell (N.dst e) = c) +
    testedWidth bits (fun p => cell (N.attach p) = c) := by
  have inside : guessedSize N cell c = ∑ e : N.Edge,
      if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0 := by
    unfold guessedSize
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro e he
      simp only [Set.mem_range,Subtype.exists,exists_prop,exists_eq_right] at he
      simp [he]
    · intro e
      simp [e.property]
  have crossing : (∑ e : Boundary N cell c, N.width e.val.val) = ∑ e : N.Edge,
      if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0 := by
    apply Fintype.sum_of_injective (fun e : Boundary N cell c => e.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    · intro e he
      have hn : ¬(cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c)) :=
        fun h => he ⟨⟨⟨e,h.1⟩,h.2⟩,rfl⟩
      simp [hn]
    · intro e
      simp [e.val.property,e.property]
  unfold suppliedSize testedWidth
  simp only [inside,Fintype.sum_sum_type,suppliedWidth,Sum.elim_inl,Sum.elim_inr]
  have portEq := filter_sum (fun p => cell (N.attach p) = c) bits
  rw [crossing,portEq]
  have point (e : N.Edge) :
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) +
      (if cell (N.src e) ≠ cell (N.dst e) ∧ (cell (N.src e) = c ∨ cell (N.dst e) = c) then N.width e else 0) +
      (if cell (N.src e) = c ∧ cell (N.dst e) = c then N.width e else 0) =
      (if cell (N.src e) = c then N.width e else 0) + (if cell (N.dst e) = c then N.width e else 0) := by
    by_cases hs : cell (N.src e) = c <;> by_cases hd : cell (N.dst e) = c <;>
      by_cases he : cell (N.src e) = cell (N.dst e) <;> simp_all
  have heq := congrArg (fun f : N.Edge → ℕ => ∑ e, f e) (funext point)
  simp only [sum_add_distrib] at heq
  omega

theorem mono {A : Type*} [Fintype A] (f : A → ℕ) (p : A → Prop) :
    testedWidth f p ≤ testedWidth (fun x => recordCost true (f x)) p := by
  unfold testedWidth
  apply sum_le_sum
  intro x _
  by_cases h : p x <;> simp [h,recordCost]

/-- All canonical wire and supplied bits fit in the paper's local expanded record count. -/
theorem wireCapacity_le (prior payload : N.Site → ℕ) :
    guessedSize N cell c + suppliedSize N cell c ≤
      localRecords N true prior payload (fun v => cell v = c) := by
  have hs := mono N.width (fun e => cell (N.src e) = c)
  have hd := mono N.width (fun e => cell (N.dst e) = c)
  have hp := mono bits (fun p => cell (N.attach p) = c)
  have he := incidence_width N cell c
  unfold localRecords
  dsimp only
  omega

end Packing.CellAddresses

namespace Packing.CellAddresses

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

end Packing.CellAddresses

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

variable (enc : Bool → Fin g → Bool) (h : Option Bool)

theorem loaded_at (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (j : Port g) :
    loaded a digit i bs (ports i j) =
      store [] [] (fun k => bs.tail.map (fun b => a.bits (digit b) k)) j := by
  cases j with
  | raw | scratch => rfl
  | lane k =>
    cases bs <;> simp [loaded, ports, store, bank, tracks, input, SymbolTape.track, List.map_map,
      Function.comp_def]

theorem loaded_outside (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (p : NativePort m g) (hp : ∀ j, ports i j ≠ p) :
    loaded a digit i bs p = initial bs p := by
  rcases p with (b | ⟨k, side⟩)
  · cases b
    · exact (hp .raw rfl).elim
    · rfl
  · obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    by_cases ht : t = i
    · subst t
      cases side
      · simp [loaded, initial, bank, tracks, input, SymbolTape.track]
      · exact (hp (.lane j) rfl).elim
    · cases side <;> simp [loaded, initial, bank, tracks, input, SymbolTape.track, ht]

end TeamPrivateInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical BigOperators

namespace CutDescriptor

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- The stored intersection width is the actual width of the named new cable. -/
theorem descriptor_width {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    (layout N bin perm m).width (e.val,b) = (descriptor N bin perm m binName e b).span := by
  let E := (N.bandOrder (label N bin perm m) e.val b).toEquiv.trans
    (offsetOrder N bin perm m binName e b).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- The allocator's increasing lookup on the old cable is exactly addition of one word offset. -/
theorem bandOrder_eq_oldBit {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin ((layout N bin perm m).width (e.val,b))) :
    ((N.bandOrder (label N bin perm m) e.val b k).val).val =
      (descriptor N bin perm m binName e b).oldBit k.val := by
  let alt := (Fin.castOrderIso (descriptor_width N bin perm m binName e b)).trans
    (offsetOrder N bin perm m binName e b)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e.val,b)) ≃o
      N.BandBits (label N bin perm m) e.val b => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e.val b) alt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptorFrozen
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

theorem frozen_tail (e : N.Edge) (he : bin e = none) :
    (layout N bin perm m).width (e,none) = N.width e := by
  let E := (N.bandOrder (label N bin perm m) e none).toEquiv.trans (frozenOrder N bin perm m e he).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- Frozen width records agree with every actual reserved row, including empty direction rows. -/
theorem frozen_width (unusedBin : ℕ) (e : N.Edge) (he : bin e = none) (b : Band D) :
    (layout N bin perm m).width (e,b) = (frozenDescriptor N unusedBin e b).span := by
  cases b with
  | none => simpa [frozenDescriptor, CutDescriptor.span, overlapWidth, cutOffset] using frozen_tail N bin perm m e he
  | some z =>
    simp only [frozenDescriptor, Option.isNone_some, Bool.false_eq_true, ite_false, CutDescriptor.span,
      overlapWidth, cutOffset, Nat.min_zero, Nat.sub_self]
    by_contra hn
    let k : Fin ((layout N bin perm m).width (e,some z)) := ⟨0,Nat.pos_of_ne_zero hn⟩
    let u := N.bandOrder (label N bin perm m) e (some z) k
    cases (frozen_label N bin perm m e he u.val).symm.trans u.property

/-- The frozen tail reads the identical ordinal of the old cable. -/
theorem frozen_oldBit (e : N.Edge) (he : bin e = none) (k : Fin ((layout N bin perm m).width (e,none))) :
    (N.bandOrder (label N bin perm m) e none k).val.val = k.val := by
  let alt := (Fin.castOrderIso (frozen_tail N bin perm m e he)).trans (frozenOrder N bin perm m e he)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e,none)) ≃o
    N.BandBits (label N bin perm m) e none => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e none) alt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenSeedDescriptorPorts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

namespace CutDescriptor

/-- Advance a port by an offset in lanes; its two strides are preserved. -/
def slice (p : Port) (offset : ℕ) : Port :=
  ⟨p.base + offset * p.laneStride, p.copyStride, p.laneStride⟩

/-- The slice on the old cable, in original bit order. -/
def oldPort (d : CutDescriptor) (p : Port) := slice p d.localStart

/-- The slice on the crossing terminal, in common matched-prefix order. -/
def terminalPort (d : CutDescriptor) (p : Port) := slice p d.ordinal

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

end Shortening.SeedIntervals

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

/-- Successful native replay yields an exact bounded path with all private choices. -/
theorem evaluate_spec {P : Table Q d} {fuel q t bits out u}
    (h : evaluate P fuel q t bits = some (out,u)) :
    ∃ n < fuel, Run P n q t bits out u := by
  induction fuel generalizing q t bits with
  | zero => simp [evaluate] at h
  | succ f ih =>
    cases ht : P q (heads t) with
    | halt a s =>
      by_cases hb : bits = []
      · subst bits
        obtain ⟨rfl, rfl⟩ : (if a then some s else none) = out ∧ t = u := by simpa [evaluate, ht] using h
        exact ⟨0, Nat.zero_lt_succ _, .stop ht⟩
      · simp [evaluate, ht, hb] at h
    | one c =>
      obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
      exact ⟨n+1, Nat.succ_lt_succ hn, .one ht hr⟩
    | two l r =>
      cases bits with
      | nil => simp [evaluate, ht] at h
      | cons b bs =>
        obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
        exact ⟨n+1, Nat.succ_lt_succ hn, .two b ht hr⟩

/-- Every native path is accepted by the choice-tape decoder at all sufficient clocks. -/
theorem evaluate_of_run {P : Table Q d} {n q t bits out u} (r : Run P n q t bits out u)
    {fuel : ℕ} (hf : n < fuel) : evaluate P fuel q t bits = some (out,u) := by
  induction r generalizing fuel with
  | stop h => cases fuel <;> simp_all [evaluate]
  | one h _ ih => cases fuel <;> simp_all [evaluate]
  | two b h _ ih => cases fuel <;> simp_all [evaluate]

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddressRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing CellSparse

open scoped Classical

variable {D m n s : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (aux : N.Site → ℕ)

/-- The supplied external block starts directly after all guessed words. -/
noncomputable def externalBase : ℕ := guessedSize N cell c + siteSize N cell c aux

/-- Absolute address of the first lane of a cable read by a fine site. -/
noncomputable def wireBase (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) : ℕ :=
  if h : cell (N.src e.val) = cell (N.dst e.val) then
    CellSlabs.start (guessedRow N cell c edgeID) (fun u => N.width u.val)
      ⟨e.val, OAI.Computability.BorderVNP.Packing.CellAddresses.ends N cell c v.property e.property h⟩
  else externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (.inl ⟨⟨e.val,h⟩, OAI.Computability.BorderVNP.Packing.CellAddresses.incidence N cell c v.property e.property⟩)

/-- Absolute start address of an attached argument port. -/
noncomputable def portBase (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) : ℕ :=
  externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (.inr ⟨p.val, (congrArg cell p.property).trans v.property⟩)

/-- Physical bit order at the start of the local checker. -/
noncomputable def bank (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c aux) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : List Bool :=
  List.ofFn g ++ (List.ofFn a ++ List.ofFn x)

end Packing.CellAddresses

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

variable (G : Wiring R r t d link inner n Edge)

/-- Reindexing the full assignment as exterior bits followed by all independent team
interior bits is a bijection, including when a wire family is empty. -/
def assignmentEquiv : ((Exterior R r link → Bool) × (Fin (R+1) → Edge → Bool)) ≃
    (Wire R r link Edge → Bool) where
  toFun p := assignments p.1 p.2
  invFun f := (fun j => f (.inr j), fun u e => f (.inl (u,e)))
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

variable [Fintype Edge]

/-- Integer value of one team of signed universal processors, after fixing the exterior
inputs and pin. Each physical interior link is summed once. -/
noncomputable def Wiring.value (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  ∑ int : Edge → Bool, ∏ j : Fin r, signedCount (G.word pin ext int u j)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowsAccess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

/-- Arithmetic address of an unselected band, after both hook rectangles. -/
theorem retainedRow (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inl c))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + bandAddress p oldEdge c.val := rfl

/-- Arithmetic address of a bank edge, after the two hook rectangles and retained-band rectangle. -/
theorem bankRow (a : A) (c : TemplateEdge e) :
    (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,c⟩))).val =
      (nEdges*(2*D+1)+nEdges*(2*D+1)) + (nEdges*(2*D+1) +
        ((Fintype.equivFin (TemplateEdge e) c).val + Fintype.card (TemplateEdge e)*(seed a).val)) := rfl

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- All bank endpoint and width columns come from the fixed template and actual public histogram. -/
theorem bank_fields (a : A) (u : TemplateEdge e) :
    let L := (output e p bin perm positive first q).layout
    let z : L.Edge := .inr (.inr ⟨a,u⟩)
    L.src z = .inr ⟨a,templateSrc e u⟩ ∧ L.dst z = .inr ⟨a,templateDst e u⟩ ∧
      L.width z = templateWidth e (blocks p.layout bin perm m a) (q a).val u := by
  rcases u with _ | ⟨u,v⟩ | ⟨u,z⟩ <;> exact ⟨rfl,rfl,rfl⟩

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStaticRowHoles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m nEdges nSeeds : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

theorem withinBand_eq {r r' : Fin nEdges} {b b' : Band D}
    (h : (withinBand r b).val = (withinBand r' b').val) : r = r' ∧ b = b' := by
  have hp := finProdFinEquiv.injective (Fin.ext h : withinBand r b = withinBand r' b')
  exact ⟨congrArg Prod.fst hp, (bandRow D).injective (congrArg Prod.snd hp)⟩

/-- The public candidate number uses only the old row, the band number and the fixed stride. -/
theorem bandCandidate_val (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    (bandCandidate e nSeeds kind row b).val =
      kind.val*(nEdges*(2*D+1)) + ((bandRow D b).val + (2*D+1)*row.val) := rfl

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- The two hook names of every selected old band agree with their public candidates. -/
theorem hook_candidate (c : ↥((partition p.layout bin perm m).selected)) :
    edgeRows e p bin perm old seed (.inl (.inl c)) = bandCandidate e nSeeds 0 (old c.val.1) c.val.2 ∧
    edgeRows e p bin perm old seed (.inl (.inr c)) = bandCandidate e nSeeds 1 (old c.val.1) c.val.2 := by
  constructor <;> apply Fin.ext
  · simp only [bandCandidate, Fin.val_zero, zero_mul, zero_add]
    rfl
  · simp only [bandCandidate, Fin.val_one, one_mul]
    rfl

/-- Every unselected old band is named by its kind-two candidate. -/
theorem retained_candidate
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    edgeRows e p bin perm old seed (.inr (.inl c)) = bandCandidate e nSeeds 2 (old c.val.1) c.val.2 := by
  apply Fin.ext
  rw [retainedRow, bandCandidate_val]
  simp only [bandAddress]
  omega

omit [NeZero D] in
theorem candidate_inj {k k' : Fin 3} {r r' : Fin nEdges} {b b' : Band D}
    (hc : bandCandidate e nSeeds k r b = bandCandidate e nSeeds k' r' b') :
    k = k' ∧ r = r' ∧ b = b' := by
  have hval := congrArg Fin.val hc
  change k.val*(nEdges*(2*D+1)) + (withinBand r b).val =
    k'.val*(nEdges*(2*D+1)) + (withinBand r' b').val at hval
  have h := (withinBand r b).isLt
  have h' := (withinBand r' b').isLt
  have hk : k = k' := by
    fin_cases k <;> fin_cases k' <;> simp_all <;> omega
  subst k'
  exact ⟨rfl, withinBand_eq (Nat.add_left_cancel hval)⟩

/-- Occupancy of all three static rectangles, including old row names that
have no cable. The selected bands appear only in kinds zero and one. -/
theorem bandCandidate_mem_iff (k : Fin 3) (r : Fin nEdges) (b : Band D) :
    bandCandidate e nSeeds k r b ∈ Set.range (edgeRows e p bin perm old seed) ↔
      ∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2) := by
  constructor
  · rintro ⟨(u|u),hu⟩
    · rcases u with c | c
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).1.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).2.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
    · rcases u with c | ⟨a,c⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((retained_candidate e p bin perm old seed c).symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_false c.property (by decide)⟩
      · have hx := congrArg Fin.val hu
        rw [bankRow] at hx
        change _ = k.val*(nEdges*(2*D+1)) + (withinBand r b).val at hx
        have hr := (withinBand r b).isLt
        have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) (show k.val ≤ 2 by omega)
        omega
  · rintro ⟨c,rfl,hc⟩
    fin_cases k
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inl v),(hook_candidate e p bin perm old seed v).1⟩
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inr v),(hook_candidate e p bin perm old seed v).2⟩
    · let v : {z : (layout p.layout bin perm m).Edge // z ∉ (partition p.layout bin perm m).selected} :=
        ⟨(c,b),fun h => (by decide : ¬(2 : Fin 3).val < 2) (hc.mp h)⟩
      exact ⟨.inr (.inl v),retained_candidate e p bin perm old seed v⟩

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenHookStaging
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing CellSparse

/-- Tie the appropriate staging slice to the actual cable word at one end of a physical hook. -/
def CutDescriptor.hookRow (d : CutDescriptor) (oldEnd : Bool) (copies : ℕ) (stage wire : Port) : Record :=
  .equal copies d.span (if oldEnd then d.oldPort stage else d.terminalPort stage) wire

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ) (positive : N.Edge → Bool) (a : A) (d : Fin D)
variable (e : {e : N.Edge // bin e = some (perm d a)})

end Shortening.SeedIntervals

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

/-- Padded width per ordered pair in Section 8.2. -/
noncomputable def pairWidth (W : ℝ) (b Z : ℕ) : ℕ :=
  b * ⌈4*W/(b*Z^2 : ℕ)⌉₊

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalPaddingBalance
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {E C L : Type*} {m : ℕ}

/-- Number of consecutive blocks in each ordered pair as in §8.2. -/
noncomputable def blocksFor (W : ℝ) (bc Z : ℕ) : ℕ := ⌈4*W/(bc*Z^2 : ℕ)⌉₊

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalEnds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped Classical

/-- An ordinal among the padded wires of a public ordered label pair. -/
abbrev Slot (n d blocks width : ℕ) :=
  (Label (n+1) d × Label (n+1) d) × Fin (blocks * width)

def cornerEquiv (n : ℕ) : (Fin n → Bool) ≃ Vertex n :=
  Equiv.piCongrRight fun _ => finTwoEquiv.symm

/-- Split a bit slot into its unique full packet incidence or singleton bit,
retaining the public pair order and contiguous within-pair block numbers. -/
def splitSlot (n d blocks width : ℕ) :
    Slot n d blocks width ≃
      (Packet n d blocks × (Vertex n × Fin width)) ⊕ SingleSlot n d blocks width := by
  let differ (p : Label (n+1) d × Label (n+1) d) := ∀ i, p.1 i ≠ p.2 i
  let pieces := ((Equiv.sumCompl differ).symm.prodCongr (Equiv.refl (Fin (blocks * width)))).trans
    (Equiv.sumProdDistrib _ _ _)
  let packet := ((Equiv.refl (FullPair (n+1) d)).prodCongr finProdFinEquiv.symm).trans
    ((packetEquiv n d blocks width).trans ((Equiv.refl _).prodCongr
      ((cornerEquiv n).prodCongr (Equiv.refl _))))
  exact pieces.trans (Equiv.sumCongr packet (Equiv.refl _))

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCubeNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing VPVNP.WireTensor VPVNP.MotifBase VPVNP.RAMSerialization
open Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {n b h K s D : ℕ}

/-- External ends of the antipodal pairs in an individual packet. -/
abbrev Ends (n : ℕ) := Vertex n × Bool

variable {E : Type*} [CommRing E]

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridRepeat
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Shortening
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (b : ℕ)

/-- Repeat every cable width in the physical grid while keeping one cable per direction
and cell. External ports carry the original copy labels. -/
abbrev repeatGrid : Network D (Fin b × P) (fun p => bits p.2) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := b * N.width e
  attach p := N.attach p.2
  position := N.position
  in_ball := N.in_ball

variable {R : Type*} [CommSemiring R]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev out := output e p bin perm positive first q
noncomputable abbrev cut := (partition p.layout bin perm m).selected
noncomputable abbrev bands := layout p.layout bin perm m

/-- An incident cable of the old site; loops carry a single local argument. -/
abbrev Incident {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (v : N.Site) :=
  {z : N.Edge // N.src z = v ∨ N.dst z = v}

/-- The live successor cable carrying one band at the old site. On a cut
self-loop the old table selects its source hook. -/
noncomputable def oldBandWire (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    Incident (out e p bin perm positive first q).layout (.inl v) :=
  if h : (z.val,b) ∈ cut (m := m) p bin perm then
    if hs : p.layout.src z.val = v then
      ⟨.inl (.inl ⟨(z.val,b),h⟩),Or.inl (congrArg Sum.inl hs)⟩
    else
      ⟨.inl (.inr ⟨(z.val,b),h⟩),Or.inl (congrArg Sum.inl (z.property.resolve_left hs))⟩
  else ⟨.inr (.inl ⟨(z.val,b),h⟩),z.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩

/-- All three physical cable kinds have exactly the width of the old band. -/
theorem oldBandWire_width (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    (out e p bin perm positive first q).layout.width (oldBandWire e p bin perm positive first q v z b).val =
      (bands (m := m) p bin perm).width (z.val,b) := by
  unfold oldBandWire
  split
  · split <;> rfl
  · rfl

open Diagonal.CellEntries

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Total width of the distinct cables incident at a site, counting a loop once. -/
noncomputable def incidentWidth (N : Network D P bits) (v : N.Site) : ℕ :=
  ∑ c : Incident N v, N.width c.val

/-- Total width of the external ports attached to a site. -/
noncomputable def portWidth [Fintype P] (N : Network D P bits) (v : N.Site) : ℕ :=
  ∑ t : {t : P // N.attach t = v}, bits t.val

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm) (v : p.layout.Site)

/-- A retained wire or a chosen hook remembers both the original cable and its band. -/
theorem oldBandWire_injective :
    Function.Injective (fun s : Incident p.layout v × Band D =>
      oldBandWire e p bin perm positive first q v s.1 s.2) := by
  let G := (output e p bin perm positive first q).layout
  let recover : G.Edge → Option (p.layout.Edge × Band D) :=
    Sum.elim (Sum.elim (fun z => some z.val) (fun z => some z.val))
      (Sum.elim (fun z => some z.val) (fun _ => none))
  have decodes (c : Incident p.layout v) (b : Band D) :
      recover (oldBandWire e p bin perm positive first q v c b).val = some (c.val,b) := by
    unfold oldBandWire
    split
    · split <;> rfl
    · rfl
  rintro ⟨c,b⟩ ⟨c',b'⟩ h
  have hpair := Option.some.inj ((decodes c b).symm.trans
    ((congrArg (fun z : Incident G (.inl v) => recover z.val) h).trans (decodes c' b')))
  have hb : b = b' := congrArg Prod.snd hpair
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) hb

/-- The physical cables at the inherited site contain all incident input bits. -/
theorem output_incidentWidth_le : incidentWidth p.layout v ≤
    incidentWidth (output e p bin perm positive first q).layout (.inl v) := by
  let bandWidth (s : Incident p.layout v × Band D) :=
    (layout p.layout bin perm m).width (s.1.val,s.2)
  have sumWidth : (∑ s, bandWidth s) = incidentWidth p.layout v := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => p.layout.sum_bands_width (label p.layout bin perm m) c.val
  rw [← sumWidth]
  classical
  let f (s : Incident p.layout v × Band D) := oldBandWire e p bin perm positive first q v s.1 s.2
  let G := (output e p bin perm positive first q).layout
  let w (c : Incident G (.inl v)) := G.width c.val
  change (∑ s, bandWidth s) ≤ ∑ c, w c
  have hf : Function.Injective f := oldBandWire_injective e p bin perm positive first q v
  calc
    _ = ∑ c ∈ Finset.univ.image f, w c := by
      rw [Finset.sum_image hf.injOn]
      exact Finset.sum_congr rfl fun s _ =>
        (oldBandWire_width e p bin perm positive first q v s.1 s.2).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPhysicalHookBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep Packing CellSparse

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ)

/-- Site receiving one of the two local checks on an incident wire. -/
def incidentSite {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) : N.Site :=
  if oldEnd then N.src z else N.dst z

/-- The named physical wire at its chosen incident site. -/
def incidentWire {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) :
    {u : N.Edge // N.src u = incidentSite N z oldEnd ∨ N.dst u = incidentSite N z oldEnd} :=
  ⟨z,by cases oldEnd <;> simp [incidentSite]⟩

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalDeclaration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Coordinate and all unordered symbol-pair row lengths advertised on the broadcast. -/
abbrev LengthDeclaration (n d : ℕ) :=
  Fin (n+1) × (Sym2 (Fin d) → Fin (n+1) → ℕ)

end Cube.Physical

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

/-- Number of counter positions scanned for one strict symbol row. -/
def packetTrials (n d blocks : ℕ) : ℕ := (d*d)^n * 2 * blocks

variable {n d blocks : ℕ}

/-- The explicit mixed-radix fields. The block is least significant, followed
by the orientation bit and the pairs at the other coordinates in order. -/
def packetDigits (n d blocks : ℕ) : Fin (packetTrials n d blocks) ≃
    ((Fin n → Fin d × Fin d) × Bool) × Fin blocks :=
  let pairs : Fin ((d*d)^n) ≃ (Fin n → Fin d × Fin d) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv.symm)
  finProdFinEquiv.symm.trans
    ((finProdFinEquiv.symm.trans (pairs.prodCongr finTwoEquiv)).prodCongr (Equiv.refl _))

/-- Validity is checked on just the remaining coordinates. -/
def packetTrialValid (t : Fin (packetTrials n d blocks)) : Prop :=
  ∀ j, ((packetDigits n d blocks t).1.1 j).1 < ((packetDigits n d blocks t).1.1 j).2

instance (t : Fin (packetTrials n d blocks)) : Decidable (packetTrialValid t) :=
  inferInstanceAs (Decidable (∀ j, ((packetDigits n d blocks t).1.1 j).1 <
    ((packetDigits n d blocks t).1.1 j).2))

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

/-- Public bound on any column, independent of the choices of summands. -/
def declarationCap (n d blocks b h s : ℕ) : ℕ :=
  Fintype.card (Packet n d blocks)*(h*s) + Fintype.card (SingleSlot n d blocks (h*b))

/-- One raw fixed-width binary word for a public range of size `limit`. -/
abbrev Code (limit : ℕ) := Fin (Nat.clog 2 limit) → Bool

/-- A broadcast of one coordinate and one word for each symbol row and each cut. -/
abbrev Broadcast (n d cap : ℕ) :=
  Code (n+1) × (Sym2 (Fin d) → Fin (n+1) → Code (cap+1))

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISA
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Store a frame word through the same fixed addressing convention. -/
def writeFrame (src address scratch : Reg) (field : Word 8) : Code :=
  .block [.publicWord address 0, .constant scratch field, .binary .add address address scratch,
    .store address src]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABlockAppend
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

theorem seq_assoc {a b c : Code} {s m es t mt} :
    Runs pub macros (.seq a (.seq b c)) s m es t mt ↔
      Runs pub macros (.seq (.seq a b) c) s m es t mt := by
  constructor
  · intro run
    obtain ⟨_, _, _, _, rfl, first, tail⟩ := Runs.seq_iff.mp run
    obtain ⟨_, _, _, _, rfl, mid, last⟩ := Runs.seq_iff.mp tail
    simpa only [List.append_assoc] using (first.seq mid).seq last
  · intro run
    obtain ⟨_, _, _, _, rfl, head, last⟩ := Runs.seq_iff.mp run
    obtain ⟨_, _, _, _, rfl, first, mid⟩ := Runs.seq_iff.mp head
    simpa only [List.append_assoc] using first.seq (mid.seq last)

/-- Running concatenated nonempty blocks is equivalent to sequencing their executions. -/
theorem Runs.block_append_iff {a b : List Code} (ha : a ≠ []) (hb : b ≠ [])
    {s m es t mt} :
    Runs pub macros (.block (a ++ b)) s m es t mt ↔
      Runs pub macros (.seq (.block a) (.block b)) s m es t mt := by
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hb
  induction a generalizing s m es t mt with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change Runs _ _ (.seq x (.block ((y :: ys) ++ (z :: zs)))) _ _ _ _ _ ↔
        Runs _ _ (.seq (.seq x (.block (y :: ys))) (.block (z :: zs))) _ _ _ _ _
      rw [← seq_assoc]
      simp only [Runs.seq_iff, ih (List.cons_ne_nil _ _)]

end RoutingISA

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

/-- A fixed assembly fragment never assigns to this register on either branch or inside a loop. -/
def Code.keeps (k : Reg) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (k ≠ d)
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.keeps k && b.keeps k
  | .whileLt _ _ a => a.keeps k
  | _ => true

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateTimeout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue
open scoped Classical

variable {Q Γ : Type} {m : ℕ} (blank mark : Γ)

/-- Initial timer with its next mark under the head. The left stack records
visited positions and can have any contents. -/
def meter (left : List Γ) : ℕ → SymbolTape Γ
  | 0 => ⟨left,blank,[]⟩
  | n+1 => ⟨left,mark,List.replicate n mark⟩

/-- Add the separate clock tape to an arbitrary native configuration. -/
def timedTapes (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) : Fin (m+1) → SymbolTape Γ :=
  Fin.cons (meter blank mark left n) ts

/-- Consume one clock mark in the very step that applies the old command. -/
def command (c : TapeCommand Q Γ m) : TapeCommand Q Γ (m+1) :=
  ⟨c.next, Fin.cons blank c.write, Fin.cons (some true) c.direction⟩

/-- Fixed finite native table. A halted computation can use its last clock
check even when all marks have been consumed. -/
noncomputable def table (P : TapeTable Q Γ m) : TapeTable Q Γ (m+1) := fun q h =>
  match P q (fun i => h i.succ) with
  | .halt a s => .halt a s
  | .one c => if h 0 = mark then .one (command blank c) else .halt false false
  | .two l r => if h 0 = mark then .two (command blank l) (command blank r) else .halt false false

variable (P : TapeTable Q Γ m) (hmark : blank ≠ mark)

end TeamPrivateTimeout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateTimeoutReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue TeamPrivateCall
open scoped Classical

variable {Q Γ : Type} {m g : ℕ}

/-- Replay on symbol tapes, retaining the precise sign (including zero) and
rejecting a noncanonical surplus or shortage of private choice bits. -/
def symbolEval (P : TapeTable Q Γ m) (blank : Γ) :
    ℕ → Q → (Fin m → SymbolTape Γ) → List Bool → Option (Option Bool)
  | 0, _, _, _ => none
  | f+1, q, ts, bits =>
    match P q (fun i => (ts i).head) with
    | .halt a s => if bits = [] then some (if a then some s else none) else none
    | .one c => symbolEval P blank f c.next (c.apply blank ts) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l
                     symbolEval P blank f c.next (c.apply blank ts) tail

variable (blank mark : Γ) (P : TapeTable Q Γ m)

end TeamPrivateTimeout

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

/-- Address of flat block position in the actual initialization memory. -/
def physicalBitAddress (team teams literal link partner pos : ℕ) : ℕ :=
  let stride := 2*literal + (teams-1)*link
  let rank := if partner < team then partner else partner-1
  pos/link * stride + literal + rank*link + pos%link

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Reject when an unsigned loop counter is outside its declared interval. -/
def requireLt (x bound : Reg) : Code := .ifLt x bound .nop .reject

/-- Reject when the two unsigned operands differ. -/
def requireEq (x y : Reg) : Code := .ifEq x y .nop .reject

/-- Set register `out` to the lower of two team numbers, and `high` to the higher. -/
def orderPair (x y out high : Reg) : Code :=
  .ifLt x y (.block [.copy out x, .copy high y]) (.block [.copy out y, .copy high x])

/-- Common constants, sizes and the four writable tables for public scheduling. -/
def tableSetup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 12 7,
  readFrame 3 62 63 1, requireLt 2 3, .binary .mul 4 3 3, .binary .sub 5 3 2,
  readFrame 6 62 63 12, readFrame 7 62 63 13, readFrame 8 62 63 16,
  readFrame 9 62 63 17, readFrame 10 62 63 18, readFrame 11 62 63 20]

/-- Clear one word per unordered-pair table address, including the unused
lower triangle. -/
def clearPairWidths : Code := .block [
  .copy 13 0, .whileLt 13 4 (.block [.binary .add 14 8 13, .store 14 0, .binary .add 13 13 1])]

/-- Process one public interval, saving the prior pair width as its first
ordinal. A co-located interval needs no paired transmission positions. -/
def tabulateInterval : Code := .block [
  .binary .mul 14 13 12, .binary .add 14 14 6, .load 15 14, requireLt 15 2,
  .binary .add 14 14 1, .load 16 14, requireLt 16 3,
  .binary .add 14 14 1, .load 17 14, requireLt 17 3,
  .binary .add 14 14 1, .load 18 14, .binary .add 29 11 13,
  .ifEq 16 17 (.store 29 0) (.block [
    orderPair 16 17 26 27, pairAddress 19 26 27 3 8, .load 20 19, .store 29 20,
    .binary .add 28 20 18, .ifLt 28 20 .reject .nop, .store 19 28]),
  .binary .add 13 13 1]

/-- Prefix the lists in record order, retaining their whole widths as word
descriptors instead of expanding their contents. -/
def intervalPass : Code := .block [.copy 13 0, .whileLt 13 7 tabulateInterval]

/-- Evaluate the arithmetic length formula for one partner. Registers 21,
22, 23 name the endpoint, relay and partner; register 28 receives the length.
Register 5 stores the strictly positive period `R−2`. -/
def scheduledLengthWord : Code := .block [
  .copy 28 0, .ifEq 21 22 .nop (.ifEq 21 23 .nop (.ifEq 22 23 .nop (.block [
    orderPair 21 23 26 27, pairAddress 19 26 27 3 8, .load 18 19,
    .copy 29 22, .ifLt 26 22 (.binary .sub 29 29 1) .nop,
    .ifLt 27 22 (.binary .sub 29 29 1) .nop,
    .ifLt 29 18 (.block [.binary .sub 28 18 1, .binary .sub 28 28 29,
      .binary .div 28 28 5, .binary .add 28 28 1]) .nop])))]

/-- Store one prefix and update the running count by quotient arithmetic. -/
def tabulatePartner : Code := .block [
  tripleAddress 24 21 22 23 3 9, .store 24 20, scheduledLengthWord,
  .binary .add 29 20 28, .ifLt 29 20 .reject .nop, .copy 20 29, .binary .add 23 23 1]

/-- Tabulate all prefix offsets for one oriented physical block, then store
its total width so that the reverse use can be placed after it. -/
def tabulateLeg : Code := .block [
  .copy 20 0, .copy 23 0, .whileLt 23 3 tabulatePartner,
  pairAddress 25 21 22 3 10, .store 25 20, .binary .add 22 22 1]

/-- The whole public cubic table; all traversal counters are held in the
fixed register bank and the only large objects are addressable arrays. -/
def offsetPass : Code := .block [
  .copy 21 0, .whileLt 21 3 (.block [
    .copy 22 0, .whileLt 22 3 tabulateLeg, .binary .add 21 21 1])]

/-- Compute the actual public schedule from interval descriptors, using the
two possible orientations of each physical block. -/
def scheduleTable : Code := .block [tableSetup, clearPairWidths, intervalPass, offsetPass]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Load the common physical sizes and verify the positive divisor, available
reference partner, and nonempty prefix. -/
def headerSetup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 14 2,
  readFrame 2 62 63 0, readFrame 3 62 63 1, readFrame 4 62 63 4,
  readFrame 5 62 63 2, readFrame 6 62 63 5, readFrame 9 62 63 25,
  requireLt 14 3, requireLt 2 3, requireLt 0 4, requireLt 0 5, requireLt 0 6,
  .binary .mul 7 4 5, .ifLt 7 6 .reject .nop,
  .ifEq 2 0 (.copy 8 1) (.copy 8 0)]

/-- Read one physical block word using the partner and flat position registers. -/
def readPhysical (partner position dst : Reg) : Code :=
  .block [.copy 30 partner, .copy 31 position, physicalAddress, .load dst 48]

/-- Range-check and save a reference bit, then increment the bit cursor. -/
def saveHeaderBit : Code := .block [
  requireLt 12 14, .binary .add 13 9 10, .store 13 12, .binary .add 10 10 1]

/-- One iteration copying the common header, including its bit-range check. -/
def copyHeaderBit : Code := .seq (readPhysical 8 10 12) saveHeaderBit
/-- Copy the reference block's common header bit by bit into contiguous memory.
The live word is checked to encode a bit at every position. -/
def copyHeader : Code := .block [
  .copy 10 0, .whileLt 10 6 copyHeaderBit]

/-- Load the reference copy, compare the two bits, and advance the cursor. -/
def compareSavedBit : Code := .block [
  .binary .add 13 9 10, .load 15 13, requireEq 12 15, .binary .add 10 10 1]

/-- One equality test against a previously stored reference bit. -/
def compareHeaderBit : Code := .seq (readPhysical 11 10 12) compareSavedBit
/-- Process a complete incident prefix, skipping the absent self block. -/
def compareHeaderPartner : Code := .block [
  .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 6 compareHeaderBit]),
  .binary .add 11 11 1]

/-- Compare every other incident prefix against the reference copy. A
disagreement rejects before any evaluation instruction runs. -/
def compareHeaders : Code := .block [
  .copy 11 0, .whileLt 11 3 compareHeaderPartner]

/-- Obtain one common header before branching. -/
def readBroadcast : Code := .block [headerSetup, copyHeader, compareHeaders]

/-- Check all positions of the team's physical input blocks against zero on
the unit branch. There are no branch guesses or private macro calls. -/
def unitLinks : Code := .block [
  headerSetup, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 7 (.block [
      .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0, .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

/-- At a relay, compare the endpoint legs using their two actual addresses,
one check per occupied local quotient. Registers 21 and 23 are the endpoints,
22 is the current team (relay), and 28 is the count for this ordered list. -/
def compareRelayPositions : Code := .block [
  .copy 16 0, .whileLt 16 28 (.block [
    .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
    .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
    requireEq 17 14, requireLt 17 2, .binary .add 16 16 1])]

/-- Scan the sparse endpoint-pair table and expand only local relay positions.
A pair in which this team is an endpoint has scheduled length zero. -/
def checkRelays : Code := .block [
  tableSetup, readFrame 22 62 63 0, .copy 21 0,
  .whileLt 21 3 (.block [
    .binary .add 23 21 1, .whileLt 23 3 (.block [
      scheduledLengthWord, compareRelayPositions, .binary .add 23 23 1]),
    .binary .add 21 21 1])]

/-- Validate the sum of the header and both direction widths, then check all
unused physical positions to the end of each incident block. -/
def checkPadding : Code := .block [
  headerSetup, readFrame 19 62 63 18, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [
      pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
      .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
      .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop,
      .whileLt 10 7 (.block [
        .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
        .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

namespace CellDispatch

/-- Load the team number and the base and length of the cell directory. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3, readFrame 3 62 63 0,
  readFrame 4 62 63 14, readFrame 5 62 63 15, .copy 6 0]

/-- Compute the next row address and read its owner. -/
def readOwner : Code := .block [.binary .mul 7 6 2, .binary .add 7 7 4, .load 8 7]

/-- Read the base and the length of the argument interval. -/
def readArgs : Code := .block [.binary .add 7 7 1, .load 9 7, .binary .add 7 7 1, .load 10 7]

/-- Advance one directory row. -/
def increment : Code := .binary .add 6 6 1

/-- Conditional private call for the row followed by the common cursor advance. -/
def body : Code := .seq readOwner (.seq
  (.ifEq 3 8 (.seq readArgs (.call 0 9 10)) .nop) increment)

end CellDispatch

/-- Visit the word-level public cell-call directory. Each row is (owner,
argument address, argument length), and only its assigned owner calls
private routine zero on that contiguous word interval. -/
def callOwnedCells : Code := .seq CellDispatch.setup (.whileLt 6 5 CellDispatch.body)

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

/-- Arithmetic bounds ensuring that the actual operation has its ordinary
natural value, including a nonzero divisor for division and remainder. -/
def addressOpFits (w : ℕ) : BinaryOp → ℕ → ℕ → Prop
  | .add, x, y => x + y < 2^w
  | .sub, x, y => y ≤ x
  | .mul, x, y => x * y < 2^w
  | .div, _, y | .mod, _, y => 0 < y
  | _, _, _ => False

/-- Every arithmetic instruction reached by this fragment fits its word, every
divisor is positive, and the fragment uses only the address-calculation opcodes. -/
def Code.safeReadOnly (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Code → (Reg → ℕ) → Prop
  | .nop, _ | .publicWord .., _ | .load .., _ | .copy .., _ => True
  | .constant _ v, _ => v.val < 2^w
  | .binary op _ x y, s => addressOpFits w op (s x) (s y)
  | .seq a b, s => a.safeReadOnly w pub mem s ∧ b.safeReadOnly w pub mem (a.evalNat pub mem s)
  | .ifLt x y a b, s => if s x < s y then a.safeReadOnly w pub mem s else b.safeReadOnly w pub mem s
  | .ifEq x y a b, s => if s x = s y then a.safeReadOnly w pub mem s else b.safeReadOnly w pub mem s
  | _, _ => False

/-- Cost at the actual burst accounting rate of the paper. -/
abbrev traceCost {w : ℕ} (es : List (TeamRAM.Event w)) : ℕ :=
  VPVNP.RAMBuckets.cost (fun e : TeamRAM.Event w ↦ e.action.extra) es

/-- A read-only calculation changes none of the registers below a given boundary. -/
def Code.protects (lo : ℕ) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (lo ≤ d.val)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.protects lo && b.protects lo
  | _ => true

end RoutingISA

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

/-- Natural value stored at a field of the physically addressed input frame. -/
def frameField (pub : Arg → ℕ) (mem : ℕ → ℕ) (i : ℕ) : ℕ := mem (pub 0 + i)

variable {w : ℕ}

/-- A genuine read-only returned path, including the charged ticks, protected
registers and the native accepting execution of the assembled word table. -/
def AddressRun (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (c : Code) (result : ℕ) : Prop :=
  ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧ (t 48).val = result ∧
    (∀ i : Reg, i.val < 30 → t i = s i) ∧
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es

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

/-- Read the physical words into the natural state. -/
def NatState.ofWords {w : ℕ} (s : Bank w) (m : Memory w) : NatState :=
  ⟨readings s, readings m⟩

/-- Natural state returned by a straight-line block with conditional branches and stores. -/
def Code.fixedEval (pub : Arg → ℕ) : Code → NatState → NatState
  | .seq a b, s => b.fixedEval pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .store a v, s => ⟨s.reg, Function.update s.mem (s.reg a) (s.reg v)⟩
  | c, s => ⟨c.evalNat pub s.mem s.reg, s.mem⟩

/-- No rejection, overflow or unsupported instruction on the taken straight-line path. -/
def Code.fixedSafe (w : ℕ) (pub : Arg → ℕ) : Code → NatState → Prop
  | .seq a b, s => a.fixedSafe w pub s ∧ b.fixedSafe w pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .store .., _ => True
  | c, s => c.safeReadOnly w pub s.mem s.reg

/-- Bounded native execution reaching a postcondition on the full physical state. -/
def BoundedRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (c : Code)
    (s : Bank w) (m : Memory w) (bound : ℕ) (post : NatState → Prop) : Prop :=
  ∃ es t mt, Runs pub macros c s m es t mt ∧ traceCost es ≤ bound ∧ post (.ofWords t mt)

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

/-- Initialization of the local team, constants, range and prefix-directory cursors. -/
def setup : Code := .block [
  readFrame 0 27 28 0, .constant 1 1, .constant 2 0, readFrame 3 27 28 12,
  readFrame 4 27 28 13, .copy 5 2, readFrame 6 27 28 20]

/-- Load a directory word and advance the cursor by one. -/
def popWord (dst cursor : Reg) : Code := .seq (.load dst cursor) (.binary .add cursor cursor 1)

/-- The seven directory fields are kind, both teams, length, source, and two destinations.
The eighth word in the separate directory is this range's ordinal within its team pair. -/
def loadRange : Code := .block [
  popWord 8 3, popWord 9 3, popWord 10 3, popWord 11 3,
  popWord 12 3, popWord 13 3, popWord 14 3, popWord 15 6, .copy 16 2]

/-- Scan a range once, terminating after its declared number of bits. -/
def scan (bit : Code) : Code :=
  .whileLt 16 11 (.seq bit (.binary .add 16 16 1))

/-- A shared range uses two local slots, or one slot at each of two remote endpoints. -/
def shared : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localShared) (scan (receive 10 13)))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- A data range uses a source bit on team A and a single destination on team B. -/
def delivery : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localData) (scan send))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- Dispatch one decoded range, rejecting a malformed type tag. -/
def dispatch : Code := .ifEq 8 2 shared (.ifEq 8 1 delivery .reject)

/-- Load, process, and advance one public range descriptor. -/
def step : Code := .block [loadRange, dispatch, .binary .add 5 5 1]

end Transmission

/-- The fixed ISA program which handles every data and shared-wire range on one team. -/
def transmitRanges : Code := .seq Transmission.setup (.whileLt 5 4 Transmission.step)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyScatter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK effect effect_runs)

/-- The pair of instructions reading a word at the record cursor and advancing it. -/
def readNext (dst : Reg) : Code := .seq (.load dst 50) (.binary .add 50 50 63)

/-- Compute the prospective new value before the unsigned overflow test. -/
def sumStep : Code := .seq (.load 55 54) (.binary .add 56 55 53)

/-- Read a complete record, check its coordinate and both additions, then store
the new tally. Each check occupies an actual instruction in the fixed ISA. -/
def body : Code := .seq (readNext 52) (.ifLt 50 51
  (.seq (readNext 53) (.ifLt 52 49
    (.seq (.binary .add 54 48 52) (.ifLt 54 48 .reject
      (.seq sumStep (.ifLt 56 55 .reject (.store 54 56)))))
    .reject))
  .reject)

/-- Fall through only after the record cursor reaches the precise end pointer. -/
def scatter : Code := .seq (.whileLt 50 51 body) (.ifEq 50 51 .nop .reject)

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- A deterministic fragment has no private burst charge, so its logical
tick cost is exactly its event count. -/
theorem Runs.deterministic_cost {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true) :
    traceCost es = es.length := by
  induction r with
  | @atom c s m a t z bits atomic action _ =>
    suffices h : a.extra = 0 by simp [traceCost,VPVNP.RAMBuckets.cost,h]
    cases c <;> try {simp [Code.isAtom,Code.deterministic] at atomic hc}
    all_goals try {simp [Code.atom,TeamRAM.Instr.action] at action; subst a; rfl}
    case binary op d x y =>
      simp only [Code.atom] at action
      split at action
      · contradiction
      · cases action; rfl
  | seq _ _ ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,List.length_append]
    exact congrArg₂ (·+·) (ih hl) (ih' hr)
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    have h := ih (by split <;> assumption)
    change 1+traceCost _ = _+1
    omega
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ ih ih' =>
    have a := ih hc
    have b := ih' hc
    simp only [traceCost,VPVNP.RAMBuckets.cost,VPVNP.RAMBuckets.cost_append,tick,
      TeamTranscript.Action.extra,List.length_cons,List.length_append] at a b ⊢
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryISA
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Load public layout words and compute the row-major loop dimensions. Register 19
counts candidates, 20 is the next output word, and 21 retains the start of the output. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2,
  readFrame 3 62 63 1, readFrame 4 62 63 2, readFrame 5 62 63 3, readFrame 6 62 63 4,
  readFrame 7 62 63 67, readFrame 8 62 63 68, readFrame 9 62 63 69,
  readFrame 10 62 63 70, .binary .add 10 10 1,
  readFrame 11 62 63 64, readFrame 12 62 63 65, readFrame 13 62 63 66,
  .binary .mul 13 13 2, .binary .div 14 5 8, .binary .add 14 14 2,
  .binary .div 15 5 2, .binary .sub 17 3 1, .binary .mul 17 17 6,
  .binary .mul 16 10 5, .binary .add 16 16 17, .binary .add 17 5 17,
  .binary .mul 18 3 4, .binary .mul 18 18 10, .binary .mul 18 18 14, .binary .add 18 13 18,
  .copy 19 0, readFrame 21 62 63 8, .copy 20 21]

/-- Compute the overlap of one source field and one uniform block. The inputs 22–25
are the source start, source width, block width and candidate block step. The outputs
26, 27, 28 and 38 hold the absolute block number, block start, overlap start and width. -/
def intersection : Code := .block [
  .binary .div 26 22 24, .binary .add 26 26 25, .binary .mul 27 26 24,
  .ifLt 22 27 (.copy 28 27) (.copy 28 22),
  .binary .add 29 22 23, .binary .add 30 27 24,
  .ifLt 30 29 (.copy 29 30) .nop,
  .ifLt 29 28 (.copy 38 0) (.binary .sub 38 29 28)]

/-- Fetch a two-word placement. Register 31 holds the placement index and the
two results are delivered to the cell and destination-start registers 36 and 37. -/
def getPlacement (base : Reg) : Code := .block [
  .binary .mul 39 31 2, .binary .add 39 base 39, .load 36 39,
  .binary .add 39 39 1, .load 37 39]

/-- One private candidate addresses a suffix of a live literal. The first bit delivered
is the overlap start relative to the physical processor tail. -/
def privateCandidate : Code := .block [
  .binary .div 31 19 2, .binary .mod 25 19 2, .binary .mul 22 31 9,
  .copy 23 9, .copy 24 15, intersection,
  .binary .div 32 26 4, .binary .mod 33 26 4, .copy 34 0,
  .binary .sub 35 5 15, .binary .sub 40 28 27, .binary .add 35 35 40,
  getPlacement 11, .binary .sub 40 28 22, .binary .add 37 37 40]

/-- One live-field candidate transports a consecutive range from the actual literal
or pinned-field source to the correct occurrence of the initial site block. -/
def liveCandidate : Code := .block [
  .binary .sub 41 19 13, .binary .div 42 41 14, .binary .mod 25 41 14,
  .binary .div 43 42 10, .binary .div 32 43 4, .binary .mod 33 43 4,
  .binary .mod 34 42 10, .binary .mul 22 33 16, .binary .mul 41 34 17,
  .binary .add 22 22 41, .copy 23 5, .copy 24 8, intersection,
  .binary .sub 35 28 22, .binary .mul 31 32 7, .binary .add 31 31 26,
  getPlacement 12, .binary .sub 40 28 27, .binary .add 37 37 40]

/-- Seven consecutive output words are calculated in registers 32–38. -/
def candidate : Code := .ifLt 19 13 privateCandidate liveCandidate

/-- Store a list of source registers at consecutive word addresses, advancing the cursor
once after every store. The emitted instruction sequence has fixed length. -/
def pushWords : List Reg → Code
  | [] => .nop
  | r :: rs => .seq (.store 20 r) (.seq (.binary .add 20 20 1) (pushWords rs))

/-- Emit a candidate if and only if it contains at least one bit, then advance to the
next candidate. -/
def rowStep : Code := .block [
  candidate, .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop,
  .binary .add 19 19 1]

/-- Compute the output row count and the address of frame word nine. -/
def finishCalc : Code := .block [.binary .sub 40 20 21,.constant 41 7,.binary .div 40 40 41,
  .publicWord 62 0,.constant 63 9,.binary .add 62 62 63]

/-- Store the populated row count in frame word 9 using the displacement of the
seven-word-aligned output cursor. -/
def finish : Code := .seq finishCalc (.store 62 40)

/-- The complete length-independent assembly fragment generating private, literal and
extra pinned-field demands from the reconstructed placements. -/
def program : Code := .block [setup, .whileLt 19 18 rowStep, finish]

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end


