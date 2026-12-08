-- Prove2me | Definitions.hex_a4.hex_bc.Def_BorderChosen433D02A
-- name    : BorderChosen433D02A
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:28:18.262276+00:00
-- url     : https://prove2.me/theorems/a4bcd33f-3db6-5895-9a66-3dd8c38129d4
-- title:
--   Cell address circuits and schedules for routed messages
-- statement:
--   The definitions describe how histograms and stable offsets determine circuit and physical addresses for cells. They also specify inherited row labels, wire messages, routing schedules and the endpoint bounds for site consistency checks. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedCellAddressPhysical.lean

import Definitions.hex_1e.hex_55.Def_BorderChosen433D01

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Packing.InheritedHook
end OAI.Computability.BorderVNP.Packing.InheritedHook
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
-- OAI.Computability.BorderVNP.RoutingSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Number of positions of the form `q * period + start` in `[0, width)`. -/
def strideCount (period start width : ℕ) : ℕ :=
  if width ≤ start then 0 else (width - 1 - start) / period + 1

theorem lt_strideCount_iff {period start width q : ℕ} (hp : 0 < period) :
    q < strideCount period start width ↔ q * period + start < width := by
  unfold strideCount
  split
  · omega
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
    omega

/-- Increasing index of the intermediate team among the permitted relays. -/
def relayRank {u w v : Fin R} (h : u ≠ w) (hv : v ∈ pool u w) : Fin (R - 2) :=
  ((pool u w).orderIsoOfFin (pool_card h)).symm ⟨v, hv⟩

theorem relay_eq_iff_rank (hR : 2 < R) {u w v : Fin R} (h : u ≠ w)
    (hv : v ∈ pool u w) (j : ℕ) :
    relay hR h j = v ↔ j % (R - 2) = (relayRank h hv).val := by
  let f := (pool u w).orderIsoOfFin (pool_card h)
  let i : Fin (R - 2) := ⟨j % (R-2), Nat.mod_lt _ (by omega)⟩
  change (f i).val = v ↔ i.val = (f.symm ⟨v,hv⟩).val
  rw [← Fin.ext_iff, OrderIso.eq_symm_apply, Subtype.ext_iff]

/-- Public count of positions, computed from the width, independent of how many
actual bits the list contains. -/
def scheduledLength (u w v : Fin R) (width : ℕ) : ℕ :=
  if h : u ≠ w then
    if hv : v ∈ pool u w then strideCount (R - 2) (relayRank h hv).val width else 0
  else 0

/-- Length of a pair's list and the exact rank of each bit on its assigned
physical leg, both obtained by quotient arithmetic. -/
def ordinalEquiv (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    ↥(pairBits hR u w v width) ≃ Fin (scheduledLength u w v width) := by
  by_cases h : u ≠ w
  · by_cases hv : v ∈ pool u w
    · let t := relayRank h hv
      have hp : 0 < R - 2 := by omega
      have mem (j : ℕ) : j ∈ pairBits hR u w v width ↔ j < width ∧ j % (R-2) = t.val := by
        rw [pairBits, dite_eq_left h, mem_filter, mem_range, relay_eq_iff_rank hR h hv]
      have len : scheduledLength u w v width = strideCount (R-2) t.val width := by
        rw [scheduledLength, dite_eq_left h, dite_eq_left hv]
      refine ⟨fun j ↦ ⟨j.val / (R-2), ?_⟩, fun q ↦ ⟨q.val * (R-2) + t.val, ?_⟩, ?_, ?_⟩
      · obtain ⟨hw, ht⟩ := (mem j.val).1 j.2
        rw [len, lt_strideCount_iff hp, ← ht, Nat.div_add_mod']
        exact hw
      · apply (mem _).2
        refine ⟨(lt_strideCount_iff hp).1 (len ▸ q.isLt), ?_⟩
        simp [Nat.mod_eq_of_lt t.isLt]
      · intro j
        apply Subtype.ext
        change j.val / (R-2) * (R-2) + t.val = j.val
        rw [← ((mem j.val).1 j.2).2, Nat.div_add_mod']
      · intro q
        apply Fin.ext
        change (q.val * (R-2) + t.val) / (R-2) = q.val
        rw [Nat.mul_comm q.val, Nat.mul_add_div hp, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
    · have hempty : pairBits hR u w v width = ∅ := by
        rw [pairBits, dite_eq_left h, filter_eq_empty_iff]
        intro j _ he
        exact hv (he ▸ (pool u w).orderEmbOfFin_mem _ _)
      rw [hempty, scheduledLength, dite_eq_left h, dite_eq_right hv]
      exact Equiv.equivOfIsEmpty _ _
  · rw [pairBits, dite_eq_right h, scheduledLength, dite_eq_right h]
    exact Equiv.equivOfIsEmpty _ _

/-- The width-only public count equals the cardinality of the actual routed bits. -/
theorem scheduledLength_eq (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    scheduledLength u w v width = pairLoad hR u w v width := by
  simpa [pairLoad] using (Fintype.card_congr (ordinalEquiv hR u w v width)).symm

/-- A whole physical leg is indexed by partner prefix sums. The table of list
lengths has just one entry per team. -/
def legEquiv (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    Hop hR width u v ≃ Fin (legLoad hR width u v) :=
  ((Equiv.sigmaCongrRight fun w ↦ ordinalEquiv hR u w v (demand width u w)).trans
    finSigmaFinEquiv).trans (finCongr (Finset.sum_congr rfl fun w _ ↦ scheduledLength_eq hR u w v _))

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamClockedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamClocked

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

variable {K Q : Type} [DecidableEq K]

omit [DecidableEq K] in
theorem reader_inj (input : K) : Function.Injective (readerPort input) := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [readerPort]

theorem startup_runs (input : K) (u : ℕ) (raw : Word) :
    (startup input u).Runs (prepSteps u raw.length) (labeledInput (Port.user input) raw) (prepared input u raw) := by
  let s := labeledInput (Port.user input) raw
  let mid := Function.update s (.tally .length) (List.replicate raw.length true)
  let small := labeledInput InputPort.input raw
  have pre := InputReader.lengthRoutine_runs small (by simp [small, labeledInput])
  have hpre : ((FiniteRoutine.ofRoutine InputReader.lengthRoutine).onPorts (readerPort input)).Runs
      (5*raw.length+2) s mid := by
    apply FiniteRoutine.runs_onPorts_framed _ (reader_inj input) (h := pre)
    · intro k; cases k <;> simp [readerPort, s, small, labeledInput]
    · intro k; cases k <;> simp [readerPort, mid, s, small, labeledInput]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .size)) ..
  have pow := SiteFuel.runs raw.length 0 0 u
  have hpow : ((FiniteRoutine.ofRoutine (SiteFuel.program u).code).onPorts Port.tally).Runs
      ((SiteFuel.program u).work (SiteFuel.initial raw.length 0 0)) mid (prepared input u raw) := by
    apply FiniteRoutine.runs_onPorts_framed _ (fun _ _ => Port.tally.inj) (h := pow)
    · intro k; cases k <;> simp [mid, s, labeledInput, Tally.encode, SiteFuel.initial]
    · intro k; cases k <;> simp [prepared, labeledInput, Tally.encode, SiteFuel.initial, SiteFuel.result, SiteFuel.powered]
    · intro p hp
      exact Function.update_of_ne (Ne.symm (hp .fuel)) ..
  exact hpre.followedBy hpow

variable [Fintype K] [Fintype Q]

end TeamClocked

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankIncidenceCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- Rows to tie selected incident cables and the site's external ports.
A cable meeting the site at both ends contributes one row. -/
noncomputable def tieRows (keep : N.Edge → Prop) (v : N.Site) : ℕ :=
  Fintype.card {c : N.Edge // keep c ∧ (N.src c = v ∨ N.dst c = v)} +
  Fintype.card {t : P // N.attach t = v}

/-- Every singleton of an actual network includes its own mandatory box record. -/
theorem one_le_siteRecords (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    1 ≤ localRecords N ex prior payload (fun u => u = v) := by
  simp [localRecords,testedWidth,boxCost,recordCost]
  omega

/-- Changing only the history and payload at the sites adds exactly the
corresponding local box charge. The incident records coincide pointwise. -/
theorem exchange_site_records (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ) (v : N.Site) :
    localRecords N ex newPrior newPayload (fun u => u = v) + boxCost ex (prior v) (payload v) =
      localRecords N ex prior payload (fun u => u = v) + boxCost ex (newPrior v) (newPayload v) := by
  simp [localRecords,testedWidth]
  omega

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellWireView
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Complete the physical cable words at this cell to an assignment on the full layout. -/
noncomputable def assignment (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : N.Assignment := fun e k =>
  if hi : cell (N.src e) = c ∧ cell (N.dst e) = c then
    guessedWords N cell c edgeID g ⟨e,hi⟩ k
  else if ho : cell (N.src e) = c ∨ cell (N.dst e) = c then
    let cross : cell (N.src e) ≠ cell (N.dst e) := fun h => hi (by rcases ho with h'|h' <;> simp_all)
    suppliedWords N cell c edgeID portID x (.inl ⟨⟨e,cross⟩,ho⟩) k
  else false

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedAddresses
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- The total length of the virtual site's canonical incoming array. -/
noncomputable def incoming := guessedSize N id v + suppliedSize N id v

/-- An exterior port word attached to the specified fine site. -/
abbrev Attached := {u : P // N.attach u = v}

/-- Start of a cable in the virtual site's incoming array, counting each self-loop once. -/
noncomputable def wireStart (z : Incident N v) : ℕ := wireBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ z

/-- Start of an attached exterior port in the same virtual array. -/
noncomputable def portStart (u : Attached N v) : ℕ := portBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ u

/-- Each physical input lane of a fine site's own tensor table. -/
abbrev InputLane := (Σ z : Incident N v, Fin (N.width z.val)) ⊕ (Σ u : Attached N v, Fin (bits u.val))

abbrev GroupLane := (Σ z : N.InsideEdge id v, Fin (N.width z.val)) ⊕
  (Σ u : Supplied N id v, Fin (suppliedWidth N id v u))

noncomputable def group : InputLane N v ≃ GroupLane N v where
  toFun
    | .inr ⟨u,k⟩ => .inr ⟨.inr u,k⟩
    | .inl ⟨z,k⟩ =>
      if h : N.src z.val = N.dst z.val then
        .inl ⟨⟨z.val,by rcases z.property with h'|h' <;> simp_all⟩,k⟩
      else .inr ⟨.inl ⟨⟨z.val,h⟩,z.property⟩,k⟩
  invFun
    | .inl ⟨z,k⟩ => .inl ⟨⟨z.val,.inl z.property.1⟩,k⟩
    | .inr ⟨.inl u,k⟩ => .inl ⟨⟨u.val.val,u.property⟩,k⟩
    | .inr ⟨.inr u,k⟩ => .inr ⟨u,k⟩
  left_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      by_cases h : N.src z.val = N.dst z.val <;> simp only [h,dite_true,dite_false]
    · rfl
  right_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      have h : N.src z.val = N.dst z.val := z.property.1.trans z.property.2.symm
      simp only [h,dite_true]
    · rcases u with u | u
      · dsimp only
        have h : N.src u.val.val ≠ N.dst u.val.val := u.val.property
        simp only [h,dite_false]
      · rfl

/-- Address bijection in the canonical physical order, including zero-width rows. -/
noncomputable def sourceOrder : InputLane N v ≃ Fin (incoming N v) :=
  (group N v).trans ((Equiv.sumCongr
    (CellSlabs.ordinal (guessedRow N id v edgeID) (fun z => N.width z.val))
    (CellSlabs.ordinal (suppliedRow N id v edgeID portID) (suppliedWidth N id v))).trans finSumFinEquiv)

omit [Fintype P] in
theorem external_zero : externalBase N id v (fun _ => 0) = guessedSize N id v := by
  simp [externalBase,siteSize]

/-- The cable address computed by the virtual-cell view is the stable ordered lane. -/
theorem wireOrdinal (z : Incident N v) (k : Fin (N.width z.val)) :
    (sourceOrder N edgeID portID v (.inl ⟨z,k⟩)).val = wireStart N edgeID portID v z+k.val := by
  by_cases h : N.src z.val = N.dst z.val
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply]
    rfl
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
    rfl

/-- An attached port's ordinal follows the same external base used by the public lookup. -/
theorem portOrdinal (u : Attached N v) (k : Fin (bits u.val)) :
    (sourceOrder N edgeID portID v (.inr ⟨u,k⟩)).val = portStart N edgeID portID v u+k.val := by
  simp [sourceOrder,group,portStart,portBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
  rfl

/-- End of every cable row, also when no lane is present to witness its fit. -/
theorem wireEnd_le (z : Incident N v) : wireStart N edgeID portID v z+N.width z.val ≤ incoming N v := by
  unfold wireStart wireBase
  split
  · exact (CellSlabs.end_le_capacity _ _ _).trans (Nat.le_add_right _ _)
  · rw [external_zero,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- End of every attached port row, including zero-width ports. -/
theorem portEnd_le (u : Attached N v) : portStart N edgeID portID v u+bits u.val ≤ incoming N v := by
  rw [portStart,portBase,external_zero,Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenHookCellBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing CellSparse

variable {D edges ports sites : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (L : Network D P bits)
variable {C : Type} (cell : L.Site → C) (c : C) (edgeID : L.Edge ↪ Fin edges) (portID : P ↪ Fin ports)
variable (siteID : L.Site ↪ Fin sites) (aux : L.Site → ℕ)
variable (v : {v : L.Site // cell v = c}) (wire : {e : L.Edge // L.src e = v.val ∨ L.dst e = v.val})

/-- One fine site's staged word and its incident hook are tied inside the same cell's bank. -/
noncomputable def stagedHookRecord (d : CutDescriptor) (oldEnd : Bool) (base : ℕ) : Record :=
  let stage : Port := ⟨CellAddresses.siteBase L cell c siteID aux v + base,0,1⟩
  let canonical : Port := ⟨CellAddresses.wireBase L cell c edgeID portID aux v wire,0,1⟩
  d.hookRow oldEnd 1 stage canonical

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankSiteView
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing CellSparse Shortening.StaticRows
open scoped Classical

variable {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → C)
variable (aux : N.Site → ℕ)

/-- The three blocks of the arbitrary bit assignment in each owning cell. -/
structure CellBanks where
  /-- Internal cable bits are guessed once per cell. -/
  guessed : ∀ c, Fin (CellAddresses.guessedSize N cell c) → Bool
  /-- Auxiliary words reserved for all sites in the cell. -/
  staged : ∀ c, Fin (CellAddresses.siteSize N cell c aux) → Bool
  /-- Endpoint and exterior data supplied to the owning cell. -/
  supplied : ∀ c, Fin (CellAddresses.suppliedSize N cell c) → Bool

variable {N cell aux} (W : CellBanks N cell aux) {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

variable (N cell aux)

/-- The actual cable word base at the named source or destination. -/
noncomputable def cableBase (z : N.Edge) (src : Bool) : ℕ :=
  let v := incidentSite N z src
  CellAddresses.wireBase N cell (cell v) edgeID portID aux ⟨v,rfl⟩ (incidentWire N z src)

end Packing.BankSite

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

/-- Install one public operand at the corresponding scratch-frame index. -/
def bootStep (i : Fin 31) : Code := .block [
  .publicWord 59 ⟨i.val + 1, by omega⟩, .constant 63 (Fin.ofNat _ i.val),
  .binary .add 62 60 63, .store 62 59]

/-- The initializer is a statically unrolled sequence of genuine stores. -/
def bootRows : (n : ℕ) → n ≤ 31 → Code
  | 0, _ => .nop
  | n+1, h => .seq (bootRows n (by omega)) (bootStep ⟨n, by omega⟩)

/-- Copy the finite parameter tuple into previously uninitialized shared RAM. -/
def bootFrame : Code := .seq (.publicWord 60 0) (bootRows 31 le_rfl)

/-- The initialization image at an intermediate program boundary. -/
def bootMemory {w : ℕ} (pub : Arg → Word w) (initial : Memory w) (count addr : ℕ) : Word w :=
  if h : (pub 0).val ≤ addr ∧ addr - (pub 0).val < count ∧ addr - (pub 0).val < 31 then
    pub ⟨addr - (pub 0).val + 1, by omega⟩
  else initial addr

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedRelabel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses

open scoped Classical

variable {D s m n : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (v : N.Site)

def loops : N.InsideEdge siteID (siteID v) ≃ N.InsideEdge id v :=
  Equiv.subtypeEquivRight fun e => by simp

def boundary_C127 : Boundary N siteID (siteID v) ≃ Boundary N id v where
  toFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  invFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def supplied_C127 : Supplied N siteID (siteID v) ≃ Supplied N id v :=
  Equiv.sumCongr (boundary_C127 N siteID v) (Equiv.subtypeEquivRight fun p => by simp)

theorem supplied_width_C127 (u : Supplied N siteID (siteID v)) :
    suppliedWidth N id v (supplied_C127 N siteID v u) = suppliedWidth N siteID (siteID v) u := by
  cases u <;> rfl

theorem supplied_row (u : Supplied N siteID (siteID v)) :
    suppliedRow N id v edgeID portID (supplied_C127 N siteID v u) =
    suppliedRow N siteID (siteID v) edgeID portID u := by
  rcases u with e | p
  · by_cases hs : N.src e.val.val = v <;> simp [supplied_C127,suppliedRow,OAI.Computability.BorderVNP.Packing.CellAddresses.endRow,boundary_C127,hs]
  · rfl

theorem sum_equiv {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (f : A → ℕ) (g : B → ℕ) (h : ∀ x, f x = g (π x)) :
    ∑ x ∈ @Finset.univ A a, f x = ∑ y ∈ @Finset.univ B b, g y :=
  @Fintype.sum_equiv _ _ ℕ a b _ π f g h

/-- Relabeling a singleton cell by its public site slot preserves its total loop width. -/
theorem guessed_relabel : guessedSize N siteID (siteID v) = guessedSize N id v := by
  unfold guessedSize
  exact sum_equiv (loops N siteID v) (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl)

/-- Relabeling the site preserves the total of all nonloop incident and attached words. -/
theorem supplied_relabel [Fintype P] : suppliedSize N siteID (siteID v) = suppliedSize N id v := by
  unfold suppliedSize
  exact sum_equiv (supplied_C127 N siteID v) (suppliedWidth N siteID (siteID v)) (suppliedWidth N id v)
    fun u => (supplied_width_C127 N siteID v u).symm

theorem start_equiv_C127 {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (r : A ↪ ℕ) (t : B ↪ ℕ) (f : A → ℕ) (g : B → ℕ)
    (hr : ∀ x, t (π x) = r x) (hw : ∀ x, g (π x) = f x) (x : A) :
    @CellSlabs.start _ a r f x = @CellSlabs.start _ b t g (π x) := by
  apply @Fintype.sum_equiv _ _ ℕ a b _ π
  intro y
  simp only [hr,hw]

/-- Cable bases computed with static site-row names agree with the intrinsic site's address. -/
theorem wire_relabel [Fintype P] (z : Incident N v) :
    wireBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ z =
    wireStart N edgeID portID v z := by
  by_cases h : N.src z.val = N.dst z.val
  · simp only [wireBase,wireStart,h,id_eq,dite_true]
    exact start_equiv_C127 (loops N siteID v) (guessedRow N siteID (siteID v) edgeID) (guessedRow N id v edgeID)
      (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl) (fun _ => rfl) _
  · simp only [wireBase,wireStart,Function.Embedding.apply_eq_iff_eq,h,id_eq,dite_false,externalBase,
      siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
    congr 1
    apply start_equiv_C127 (supplied_C127 N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width_C127 N siteID v)

/-- Exterior port bases computed using static site rows agree with the intrinsic addresses. -/
theorem port_relabel [Fintype P] (p : Attached N v) :
    portBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ p =
    portStart N edgeID portID v p := by
  simp only [portStart,portBase,externalBase,siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
  congr 1
  apply start_equiv_C127 (supplied_C127 N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width_C127 N siteID v)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchSortBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort

variable {σ : Type*} [Fintype σ] {b w : ℕ}

/-- The complete bit records are in ascending numeric order after all phases. -/
theorem phases_monotone (f : Frame σ (Pins b w)) (x : σ → Bool) :
    Monotone (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i,k))) := by
  rw [phases_correct]
  exact sort_monotone ..

/-- All sorted bit records form a permutation of the original records, including
the full payload fields, padding rows, and all multiplicities. -/
theorem phases_perm (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (List.ofFn (fun i : Fin (2 ^ b) => fun k => (phases b le_rfl f).eval x (i,k))).Perm
      (List.ofFn (fun i : Fin (2 ^ b) => fun k => f.eval x (i,k))) := by
  let raw := fun i : Fin (2 ^ b) => fun k => f.eval x (i,k)
  have h := sort_perm b true (fun i => value (raw i))
  change (List.ofFn (sort b true (fun i => value (fun k => f.eval x (i,k))))).Perm _ at h
  rw [← phases_correct] at h
  have hbits := h.map (Function.invFun (@value w))
  have hinv (v : Fin w → Bool) : Function.invFun value (value v) = v :=
    Function.leftInverse_invFun (value_injective w) v
  simpa only [List.map_ofFn, Function.comp_def, hinv, raw] using hbits

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchVerifierCountWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

/-- Sorting the physical rows reindexes the complete binary words by a permutation. -/
theorem phases_order {σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) : ∃ π : Equiv.Perm (Fin (2^b)), ∀ i j,
      (phases b le_rfl f).eval x (i,j) = f.eval x (π i,j) := by
  let raw (i : Fin (2^b)) := value (fun j => f.eval x (i,j))
  let sorted (i : Fin (2^b)) := value (fun j => (phases b le_rfl f).eval x (i,j))
  let π := Tuple.sort raw
  have hp : (List.ofFn sorted).Perm (List.ofFn raw) := by
    simpa only [List.map_ofFn, Function.comp_def, sorted, raw] using (phases_perm f x).map value
  have hmono : Monotone (raw ∘ π) := Tuple.monotone_sort _
  have eq : sorted = raw ∘ π := List.ofFn_injective <|
    (hp.trans (π.ofFn_comp_perm raw).symm).eq_of_pairwise'
      (phases_monotone f x).sortedLE_ofFn.pairwise hmono.sortedLE_ofFn.pairwise
  exact ⟨π, fun i j => congrFun (value_injective w (congrFun eq i)) j⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Seven natural parameters consumed by the finite common-prefix reader. -/
structure BroadcastFrame where
  /-- Number of the team running the evaluator. -/
  team : ℕ
  /-- Total number of teams. -/
  teams : ℕ
  /-- Processor count per team. -/
  processors : ℕ
  /-- Length of each literal and each extra pin field. -/
  literal : ℕ
  /-- Exterior field width per processor and other team. -/
  link : ℕ
  /-- Number of common prefix bits per unordered physical block. -/
  header : ℕ
  /-- Address of the private copy of the common header. -/
  dst : ℕ

/-- Number of input words belonging to one processor. -/
def BroadcastFrame.stride (f : BroadcastFrame) : ℕ := 2*f.literal + (f.teams-1)*f.link

/-- Capacity of one whole physical link block. -/
def BroadcastFrame.capacity (f : BroadcastFrame) : ℕ := f.link*f.processors

/-- Public reference partner for this team. -/
def BroadcastFrame.partner (f : BroadcastFrame) : ℕ := if f.team = 0 then 1 else 0

/-- The seven fields have the declared values in the addressed memory image. -/
def BroadcastFrame.At (f : BroadcastFrame) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 0 = f.team ∧ frameField pub mem 1 = f.teams ∧
  frameField pub mem 2 = f.processors ∧ frameField pub mem 3 = f.literal ∧
  frameField pub mem 4 = f.link ∧ frameField pub mem 5 = f.header ∧ frameField pub mem 25 = f.dst

/-- Numeric word, input, and allocation bounds used at startup. -/
structure BroadcastFrame.Fits (f : BroadcastFrame) (w frameBase : ℕ) : Prop where
  /-- The relay pool is nonempty. -/
  three : 2 < f.teams
  /-- The caller is a live team. -/
  own : f.team < f.teams
  /-- At least one physical processor. -/
  procs : 0 < f.processors
  /-- Positive exterior link width. -/
  width : 0 < f.link
  /-- A branch bit occurs in the common prefix. -/
  branch : 0 < f.header
  /-- The entire common prefix occurs in every block. -/
  cap : f.header ≤ f.capacity
  /-- The packed frame follows all processor input words. -/
  input : f.processors*f.stride ≤ frameBase
  /-- The broadcast copy does not overlap the frame. -/
  frame : frameBase+31 ≤ f.dst
  /-- All addresses, including the end sentinel, fit at the physical word width. -/
  out : f.dst+f.header < 2^w

/-- Registers initialized by `headerSetup` and retained throughout the scan. -/
def BroadcastFrame.Stable (f : BroadcastFrame) (s : Reg → ℕ) : Prop :=
  s 0 = 0 ∧ s 1 = 1 ∧ s 2 = f.team ∧ s 3 = f.teams ∧ s 4 = f.link ∧
  s 5 = f.processors ∧ s 6 = f.header ∧ s 7 = f.capacity ∧ s 8 = f.partner ∧
  s 9 = f.dst ∧ s 14 = 2

/-- Flat physical input address in this team's processor segment. -/
def BroadcastFrame.addr (f : BroadcastFrame) (partner bit : ℕ) : ℕ :=
  physicalBitAddress f.team f.teams f.literal f.link partner bit

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Read the literal geometry and the destination directory from the true
scratch frame. One word at the designated offset is consumed per processor. -/
def literalAdviceSetup : Code := .block [
  readFrame 30 62 63 1, readFrame 31 62 63 2, readFrame 32 62 63 3, readFrame 33 62 63 4,
  readFrame 34 62 63 26, readFrame 35 62 63 27, readFrame 36 62 63 28,
  .constant 39 0, .constant 40 1, .constant 41 2, requireLt 34 32, .ifLt 31 35 .reject .nop,
  .binary .sub 38 30 40, .binary .mul 38 38 33, .binary .mul 37 32 41, .binary .add 38 38 37]

/-- Read the selected literal bit of the current processor, test its Boolean
word encoding and store the word at its consecutive advice-array address. -/
def literalAdviceBit : Code := .block [
  .binary .mul 42 39 38, .binary .add 42 42 34, .load 43 42, requireLt 43 41,
  .binary .add 44 36 39, .store 44 43, .binary .add 39 39 40]

/-- The finite startup fragment that copies strided program advice into
contiguous addressed memory for the entry-circuit reader. -/
def readLiteralAdvice : Code := .seq literalAdviceSetup (.whileLt 39 35 literalAdviceBit)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCopy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The reference block after the first `count` positions have been copied. -/
def BroadcastFrame.copied (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ) : ℕ :=
  if f.dst ≤ addr ∧ addr-f.dst < count then m (f.addr f.partner (addr-f.dst)) else m addr

/-- A team has a valid zero-or-one word at every reference prefix position. -/
def BroadcastFrame.ReferenceBits (f : BroadcastFrame) (m : ℕ → ℕ) : Prop :=
  ∀ i < f.header, m (f.addr f.partner i) < 2

def CopyAt (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop :=
  f.Stable z.reg ∧ z.reg 10 = i ∧ z.mem = f.copied original i

end RoutingISA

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

/-- Completeness, time, and soundness of the check at one incident partner. -/
structure PartnerCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (teams team cost : ℕ) (c : Code) (Inv : Bank w → Prop) (ok : ℕ → Prop) : Prop where
  /-- A valid block passes within the declared allowance. -/
  complete : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ok i →
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ cost ∧ Inv t ∧ t 11 = s 11
  /-- A returning block has passed the test on its actual physical input. -/
  sound : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ∀ {es t mt},
    Runs pub macros c s m es t mt → mt = m ∧ Inv t ∧ t 11 = s 11 ∧ ok i

/-- The partner counter is independent of the persistent setup registers. -/
structure PartnerRegs (teams team : ℕ) (Inv : Bank w → Prop) : Prop where
  /-- Increment register, local team and total team count. -/
  values : ∀ s, Inv s → (s 1).val = 1 ∧ (s 2).val = team ∧ (s 3).val = teams
  /-- Overwriting the loop counter preserves the persistent setup. -/
  counter : ∀ s, Inv s → ∀ v, Inv (Function.update s 11 v)

/-- The literal outer loop, including the branch which skips the caller. -/
def partnerLoop (other : Code) : Code :=
  .whileLt 11 3 (.seq (.ifEq 11 2 .nop other) (.binary .add 11 11 1))

variable {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {R u cost : ℕ} {Inv : Bank w → Prop} {ok : ℕ → Prop} {c : Code}

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Inspect one physical word, reject a nonzero value, and advance the position. -/
def zeroScanBody : Code := .block [
  .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
  .binary .add 10 10 1]

/-- Inspect the interval from register 10 up to the bound in register 7. -/
def zeroScan : Code := .whileLt 10 7 zeroScanBody

/-- Literal memory address of one physical position of the specified partner. -/
def zeroScanAddr (pub : Arg → ℕ) (mem : ℕ → ℕ) (partner pos : ℕ) : ℕ :=
  physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
    (frameField pub mem 3) (frameField pub mem 4) partner pos

/-- Bounds needed for unsigned address computation throughout the scanned interval. -/
structure ZeroScanRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (partner start limit : ℕ) : Prop where
  /-- Address of the last frame word used by physical addressing. -/
  frame : pub 0 + 4 < 2 ^ w
  /-- Positive number of teams. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive width of the exterior field. -/
  linkPos : 0 < frameField pub mem 4
  /-- The scanned partner is distinct from the scanning team. -/
  distinct : partner ≠ frameField pub mem 0
  /-- The complete processor input stride fits. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2 ^ w
  /-- Each addressed input word lies within the word address space. -/
  address (j : ℕ) : start ≤ j → j < limit → zeroScanAddr pub mem partner j < 2 ^ w

def protectedRegs {w : ℕ} (s t : Bank w) : Prop :=
  ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

/-- The scan returns at the limit and preserves every low register except the
cursor and the register receiving the loaded bit. -/
def ZeroScanResult {w : ℕ} (s t : Bank w) : Prop :=
  (t 10).val = (s 7).val ∧ ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

theorem requireEq_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  cases r with
  | atom h _ _ => cases h
  | ifEq h =>
    by_contra hn
    simp only [hn, ite_false] at h
    cases h with | atom h _ _ => cases h

def zeroRange {w : ℕ} (pub : Arg → Word w) (m : Memory w) (s : Bank w) : Prop :=
  ∀ j, (s 10).val ≤ j → j < (s 7).val →
    (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0

end RoutingISA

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

/-- Registers held across the scan of incident partner blocks. -/
def partnerInv {w : ℕ} (f : BroadcastFrame) (base : ℕ) (s : Bank w) : Prop :=
  f.Stable (readings s) ∧ (s 19).val = base

/-- All physical words in the suffix of the designated partner block are zero. -/
def BroadcastFrame.ZeroFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (start i : ℕ) : Prop :=
  ∀ j, start ≤ j → j < f.capacity → mem (f.addr i j) = 0

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACheckLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- A checked fragment returns precisely when its stated test succeeds. Every
returned path satisfies the postcondition, and successful tests have a path
within the specified tick allowance. -/
structure TestRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (cost : ℕ) (ok : Prop)
    (post : NatState → Prop) : Prop where
  /-- Completeness with the actual traced cost. -/
  complete : ok → BoundedRun pub macros c s m cost post
  /-- Converse on arbitrary returning runs. -/
  sound {es t mt} : Runs pub macros c s m es t mt → ok ∧ post (.ofWords t mt)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {c a b : Code}
  {s : Bank w} {m : Memory w} {cost ca cb : ℕ} {ok oa ob : Prop} {P Q : NatState → Prop}

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- The actual expected bit and the way it reaches its packet slot. -/
inductive Position
  | selector (bit : Bool) | crossing (bit : Bool) | localBit (bit : Bool) | unused

/-- Routed bits carry no local choice. -/
def Position.digit : Position → Digit
  | .selector _ => .selector | .crossing _ => .crossing | .localBit b => .privateBit b | .unused => .unused

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISABins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Compute both indices, fetch the head, and clear the incident sum registers. -/
def cableStart : Code := .block [.binary .div 3 37 0, .binary .mod 4 37 0,
  .binary .add 31 35 37, .binary .add 25 28 1, .load 24 25, .copy 26 23, .copy 27 23]

/-- A data bin needs one aggregated data word and no traversal. -/
def dataBin : Code := .block [.binary .sub 3 37 38, .binary .add 31 36 3,
  .binary .add 25 34 1, .load 26 25, .binary .mul 26 26 0,
  .ifEq 2 3 (.binary .mul 27 26 0) (.copy 27 23)]

/-- Obtain a true cache address and the two sums of its incident contributions. -/
def binContrib : Code := .ifLt 37 38 (.seq cableStart scan) dataBin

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

/-- Total number of flat secondary pin positions. -/
def Layout.count (L : Layout) : ℕ := L.processors * L.literal

/-- Positions at which an independent substitution bit is chosen. -/
def Layout.active (L : Layout) (x : ℕ) : Prop := L.team = 0 ∧ x < L.width

/-- The ordinary public frame fields read by the initialization code. -/
structure Frame (L : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Field zero holds the caller's team number. -/
  team : frameField pub mem 0 = L.team
  /-- Field one holds the number of teams. -/
  teams : frameField pub mem 1 = L.teams
  /-- Field two holds the processor count. -/
  processors : frameField pub mem 2 = L.processors
  /-- Field three holds the literal width. -/
  literal : frameField pub mem 3 = L.literal
  /-- Field four holds the link width. -/
  link : frameField pub mem 4 = L.link
  /-- Field 21 holds the substitution array base. -/
  ibase : frameField pub mem 21 = L.ibase
  /-- Field 22 holds the live-copy base. -/
  hbase : frameField pub mem 22 = L.hbase
  /-- Field 23 holds the true index width. -/
  width : frameField pub mem 23 = L.width
  /-- Field 24 holds the reference index base. -/
  starbase : frameField pub mem 24 = L.starbase

/-- Numeric values of the persistent registers at flat position `x`. -/
structure Ready {w : ℕ} (L : Layout) (x : ℕ) (s : Bank w) : Prop where
  /-- Caller team in register zero. -/
  team : readings s 0 = L.team
  /-- Literal one in register one. -/
  one : readings s 1 = 1
  /-- Literal zero in register two. -/
  zero : readings s 2 = 0
  /-- Literal width in register three. -/
  literal : readings s 3 = L.literal
  /-- Processor stride in register four. -/
  stride : readings s 4 = L.stride
  /-- Second-field offset in register five. -/
  offset : readings s 5 = L.offset
  /-- Current flat cursor in register six. -/
  cursor : readings s 6 = x
  /-- Total flat position count in register seven. -/
  count : readings s 7 = L.count
  /-- Genuine index width in register eight. -/
  width : readings s 8 = L.width
  /-- Substituted-array base in register nine. -/
  ibase : readings s 9 = L.ibase
  /-- Live-copy base in register ten. -/
  hbase : readings s 10 = L.hbase
  /-- Public reference base in register eleven. -/
  starbase : readings s 11 = L.starbase

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingWireMessages
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

/-- A leg starts at an endpoint distinct from its relay. -/
theorem hop_ne_relay {R : ℕ} {hR : 2 < R} {width : Fin R → Fin R → ℕ}
    {u v : Fin R} (p : Hop hR width u v) : u ≠ v := by
  obtain ⟨j,i,hi⟩ := p
  by_cases h : u = j
  · simp only [pairBits,dite_eq_right (not_ne_iff.mpr h),Finset.notMem_empty] at hi
  · rw [pairBits,dite_eq_left h] at hi
    exact (Finset.mem_filter.mp hi).2 ▸ (relay_ne_endpoints hR h i).1.symm

/-- Geometry of the four consecutive regions in every unordered physical block. -/
structure WireLayout (R r link : ℕ) where
  /-- Enough teams for a nonempty relay pool. -/
  three : 2 < R
  /-- All teams use the same public unordered demand lists. -/
  width : Fin R → Fin R → ℕ
  /-- Length of the common broadcast in each block. -/
  header : ℕ
  /-- Both directed uses and the header fit in the real physical block. -/
  fits (b : Block R) : header + legLoad three width b.val.1 b.val.2 +
    legLoad three width b.val.2 b.val.1 ≤ r*link

namespace WireLayout

variable {R r link : ℕ} (L : WireLayout R r link)

/-- The number of unused physical bits on one block. -/
def slack (b : Block R) : ℕ :=
  r*link-(L.header+legLoad L.three L.width b.val.1 b.val.2+legLoad L.three L.width b.val.2 b.val.1)

/-- Every unused physical bit carries its unordered block and its suffix index. -/
abbrev Padding := (b : Block R) × Fin (L.slack b)

/-- The logical variable occupying a word of the physical unordered block. -/
abbrev Slot (b : Block R) :=
  Fin L.header ⊕ Hop L.three L.width b.val.1 b.val.2 ⊕
  Hop L.three L.width b.val.2 b.val.1 ⊕ Fin (L.slack b)

/-- The four regions, in the exact order tested by the word RAM. -/
def position (b : Block R) : L.Slot b ≃ Fin (r*link) :=
  let hi := (Equiv.sumCongr (legEquiv L.three L.width b.val.2 b.val.1) (Equiv.refl _)).trans finSumFinEquiv
  let lo := (Equiv.sumCongr (legEquiv L.three L.width b.val.1 b.val.2) hi).trans finSumFinEquiv
  ((Equiv.sumCongr (Equiv.refl _) lo).trans finSumFinEquiv).trans (finCongr (by
    dsimp [slack]
    have := L.fits b
    omega))

/-- The actual bit-coordinate space, per block, is processor number times
local link position in row-major order. -/
def coordinates (b : Block R) : L.Slot b ≃ Fin r × Fin link :=
  (L.position b).trans finProdFinEquiv.symm

/-- The typed message value in each of the four regions. -/
def regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding)
    (b : Block R) : L.Slot b → Bool :=
  Sum.elim (m.broadcast b) (Sum.elim (m.hop b.val.1 b.val.2)
    (Sum.elim (m.hop b.val.2 b.val.1) (fun i ↦ m.padding ⟨b,i⟩)))

/-- Recover a typed message from the bit values on the four regions. -/
def fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  broadcast b i := value b (.inl i)
  hop u v p := if h : u < v then value ⟨(u,v),h⟩ (.inr (.inl p))
    else if h' : v < u then value ⟨(v,u),h'⟩ (.inr (.inr (.inl p)))
    else false
  padding i := value i.1 (.inr (.inr (.inr i.2)))

theorem values_fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    L.regionValues (L.fromRegions value) = value := by
  funext b s
  rcases s with a | a | a | a
  · rfl
  · simp [regionValues,fromRegions,b.property]
  · simp [regionValues,fromRegions,b.property,not_lt.mpr b.property.le]
  · rfl

theorem from_regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding) :
    L.fromRegions (L.regionValues m) = m := by
  cases m with
  | mk broadcast hop pad =>
    unfold fromRegions
    congr 1
    funext u v p
    rcases lt_or_gt_of_ne (hop_ne_relay p) with h | h
    · simp [regionValues,h]
    · simp [regionValues,h,not_lt.mpr h.le]

/-- No physical wire bits or message variables are gained or lost when
partitioning the actual exterior array into common headers, both legs, and padding. -/
def exteriorEquiv : (Block R × Fin r × Fin link → Bool) ≃
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  toFun ext := L.fromRegions (fun b s ↦ ext (b,L.coordinates b s))
  invFun m := fun x ↦ L.regionValues m x.1 ((L.coordinates x.1).symm x.2)
  left_inv ext := by
    funext x
    dsimp only
    rw [L.values_fromRegions]
    simp
  right_inv m := by
    have h : (fun b s ↦ L.regionValues m b ((L.coordinates b).symm (L.coordinates b s))) =
        L.regionValues m := by funext b s; simp
    dsimp only
    rw [h,L.from_regionValues]

end WireLayout
end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAdviceProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The address directory for one bit of advice in each of the first processors. -/
structure AdviceLayout where
  /-- Offset from the start of each source processor's literal. -/
  offset : ℕ
  /-- Number of actual copied words. -/
  count : ℕ
  /-- Start of the consecutive output array. -/
  dst : ℕ

/-- The three directory entries are loaded from the original shared-memory frame. -/
def AdviceLayout.At (a : AdviceLayout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 26 = a.offset ∧ frameField pub mem 27 = a.count ∧ frameField pub mem 28 = a.dst

/-- Address of the advice bit in the literal field of the specified processor. -/
def AdviceLayout.src (a : AdviceLayout) (f : BroadcastFrame) (i : ℕ) := i*f.stride+a.offset

/-- The physical source and destination intervals are addressable and disjoint. -/
structure AdviceLayout.Fits (a : AdviceLayout) (f : BroadcastFrame) (w base : ℕ) : Prop where
  /-- The source offset belongs to the first literal, before the exterior bits. -/
  literal : a.offset < f.literal
  /-- There is an initialized processor segment for every requested advice bit. -/
  count : a.count ≤ f.processors
  /-- Every destination word fits. -/
  dest : a.dst + a.count ≤ 2^w
  /-- Stores cannot overwrite any part of an initialized processor tape. -/
  sourceDisjoint : ∀ x < f.processors*f.stride, ¬ (a.dst ≤ x ∧ x-a.dst < a.count)
  /-- Stores cannot overwrite any of the 31 boot-frame fields. -/
  frameDisjoint : ∀ j < 31, ¬ (a.dst ≤ base+j ∧ base+j-a.dst < a.count)

/-- The array after processing the first `n` source processors. -/
def AdviceLayout.copied (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (n x : ℕ) : ℕ :=
  if a.dst ≤ x ∧ x-a.dst < n then original (a.src f (x-a.dst)) else original x

structure AdviceState (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (i : ℕ) (z : NatState) : Prop where
  off : z.reg 34 = a.offset
  count : z.reg 35 = a.count
  dst : z.reg 36 = a.dst
  stride : z.reg 38 = f.stride
  cursor : z.reg 39 = i
  one : z.reg 40 = 1
  two : z.reg 41 = 2
  memory : z.mem = a.copied f original i
  keep : ∀ j : Reg, j.val < 30 → z.reg j = bank j

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamNativeAssignment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Commit one owner and its increased load, then advance the group cursor. -/
def commitGroup : Code := .block [
  .binary .add 14 5 8, .load 15 14, .binary .add 16 11 15,
  .binary .add 17 7 8, .store 17 10, .binary .add 18 6 10, .store 18 16,
  .binary .add 8 8 1]

/-- Process all groups in numeric symbol order. -/
def assignmentLoop : Code := .seq (.copy 8 0) (.whileLt 8 4 (teamMinimum.seq commitGroup))

/-- Section 8.2's native frame read, team initialization, and group traversal. -/
def assignGroupsNative : Code := loadTeamLayout.seq (clearTotals.seq assignmentLoop)

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

instance (L : Layout) (x : ℕ) : Decidable (L.active x) := inferInstanceAs
  (Decidable (L.team = 0 ∧ x < L.width))

def condition : Code :=
  .ifEq 0 2 (.ifLt 6 8 chooseRealPin (.copy 15 2)) (.copy 15 2)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Bounds on each of the arithmetic addresses calculated by a pin-preparation step. -/
structure LoopFits (w : ℕ) (L : Layout) : Prop where
  /-- The processor bit width used as divisor is positive. -/
  literal : 0 < L.literal
  /-- Physical addresses of live inputs fit in a word. -/
  live : ∀ x < L.count, livePinAddress L.teams L.literal L.link x < 2^w
  /-- Every substituted position has an address in range. -/
  substitute : ∀ x < L.count, L.ibase+x < 2^w
  /-- Every active live-copy address fits in a word. -/
  copy : ∀ x < L.count, L.active x → L.hbase+x < 2^w

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentBucketPrefixSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- One cell's histogram entry is zeroed before the input scan. -/
def clearStep : Code := .block [
  .constant 11 1, .constant 12 0, .binary .add 13 10 10, .binary .add 13 5 13,
  .binary .add 13 13 11, .store 13 12, .binary .add 10 10 11]

/-- Read the cell from a four-word row and increment the selected histogram word. -/
def countStep : Code := .block [
  .constant 11 1, .constant 12 4, .binary .mul 13 12 10, .binary .add 13 2 13, .load 14 13,
  .binary .add 13 14 14, .binary .add 13 5 13, .binary .add 13 13 11, .load 14 13,
  .binary .add 14 14 11, .store 13 14, .binary .add 10 10 11]

/-- Install the exclusive prefix in the header and cursor, then add this cell's count. -/
def scanStep : Code := .block [
  .constant 11 1, .binary .add 12 10 10, .binary .add 12 5 12, .binary .add 13 12 11,
  .load 13 13, .store 12 15, .binary .add 14 7 10, .store 14 15,
  .binary .add 15 15 13, .binary .add 10 10 11]

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentBucketPrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Clear and count the histogram, reset the accumulator, then prefix-scan the cells. -/
def prefixProgram : Code := (forEach 10 4 clearStep).seq ((forEach 10 3 countStep).seq
  ((Code.constant 15 0).seq (forEach 10 4 scanStep)))

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentBucketScatterStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the four source words before storing the three payload words. The cell
cursor is the next record index inside its stable bucket. -/
def scatterStep : Code := .block [
  .constant 24 4,.binary .mul 14 24 13,.binary .add 14 2 14,.load 15 14,
  .binary .add 16 7 15,.load 17 16,.constant 24 3,.binary .mul 18 24 17,.binary .add 18 6 18,
  .constant 11 1,.binary .add 14 14 11,.load 19 14,.binary .add 14 14 11,.load 20 14,
  .binary .add 14 14 11,.load 21 14,
  .store 18 19,.binary .add 18 18 11,.store 18 20,.binary .add 18 18 11,.store 18 21,
  .binary .add 17 17 11,.store 16 17,.binary .add 13 13 11]

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (l : Layout) (tag : Fin l.rows → Fin l.cells) (payload : Fin l.rows → Fin 3 → ℕ)

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentBucketScatter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An address is outside this half-open allocation. -/
def Outside (a size addr : ℕ) : Prop := addr < a ∨ a+size ≤ addr

theorem outside_of_apart {a n b m i : ℕ} (h : apart a n b m) (hi : i < n) :
    Outside b m (a+i) := by rcases h with h|h <;> unfold Outside <;> omega

variable {l : Layout} (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ)

/-- Scatter the chronological quadruple directory once, copying only its three
actual words per retained interval and charging one constant per input row. -/
def scatter : Code := forEach 13 3 scatterStep

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAConstants
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

open VPVNP VPVNP.BurstRAM

/-- Digits for a natural number, using its own minimal binary width. -/
def digits (x : ℕ) : List Bool := BurstRAM.wordBits (⟨x,Nat.lt_size_self x⟩ : Word x.size)

/-- Build one fixed value in register 58; register 57 holds one. -/
def literal : List Bool → Code
  | [] => .constant 58 0
  | b::bs => .seq (literal bs) (.seq (.binary .add 58 58 58)
      (if b then .binary .add 58 58 57 else .nop))

/-- Emit the indicated word, then advance the memory cursor. -/
def emitWord (x : ℕ) : Code :=
  .seq (literal (digits x)) (.seq (.store 56 58) (.binary .add 56 56 57))

/-- Statically linked word construction and consecutive stores. -/
def emitWords : List ℕ → Code
  | [] => .nop
  | x::xs => .seq (emitWord x) (emitWords xs)

/-- Set the output cursor from the real frame and install the table. -/
def atField (field : Word 8) (xs : List ℕ) : Code :=
  .block [readFrame 56 62 63 field,.constant 57 1,emitWords xs]

end RoutingISA.Constants

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramNetwork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {b k w : ℕ}

theorem expanded_eval (x : Raw b k w → Bool) (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) :
    (expanded b k w).eval x (i,j) = rawWord x i j := by
  have hid : (Frame.initial (id : Raw b k w → Raw b k w)).eval x = x :=
    funext fun i => Frame.initial_eval id x i
  simp only [expanded, Frame.step_eval, hid]
  exact congrFun (record_map (StatementCircuit.Expr.eval x) ..) j

theorem prepare_size (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) : (prepare i j).size = 1 := by
  let he := record_map StatementCircuit.Expr.size
    (fun l : Fin k => (StatementCircuit.Expr.input (i,.inl l) : Expr (Raw b k w)))
    (StatementCircuit.Expr.input (i,.inr (.inl ())))
    (fun l : Fin b => StatementCircuit.Expr.const ((numberWords b).symm i l))
    (fun l : Fin w => StatementCircuit.Expr.input (i,.inr (.inr l)))
  exact congrFun (he.trans (record_const 1)) j

/-- Width of the expanded input is charged once per row. -/
theorem expanded_size (b k w : ℕ) : (expanded b k w).size ≤ 2^b*((w+b)+1+k) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw b k w → Raw b k w))
    (fun ij : Expanded b k w => prepare ij.1 ij.2) 1 (fun ij => (prepare_size ij.1 ij.2).le)
  simpa [expanded, Pins] using h

theorem returnBlock_eval (s : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (returnBlock b k w).eval s (i,j) =
      prepend (fun d => s (i,ordinalPin k w d)) (fun d => (totals b k w).eval s (i,d)) j := by
  simp only [returnBlock, Frame.select_eval]
  rw [show (totals b k w).withInput.eval s (prepend (fun d => Sum.inl (i,ordinalPin k w d))
    (fun d => Sum.inr (i,d)) j) = _ from congrFun (prepend_map ((totals b k w).withInput.eval s) ..) j]
  simp [Function.comp_def]

/-- Gate count for both shared sorts, all additions, and both ordinal wiring layers. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.scan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (returnRows b k w)
  change (totals b k w).size ≤ _ at h₃
  simp only [returnRows, Frame.subst_size, returnBlock, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, Frame.select_size, returnRows, returnBlock]
  nlinarith only [h₁,h₂,h₃,h₄]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAUnitPartner
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Initialize the position to zero and scan every physical word of this partner. -/
def unitPartner : Code := .seq (.copy 10 0) zeroScan

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingTicks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Guard and setup ticks for the outer loop and one complete physical scan per partner. -/
def BroadcastFrame.linkCheckTicks (f : BroadcastFrame) (setup extra : ℕ) : ℕ :=
  setup + f.teams * (extra + f.capacity * (zeroScanBody.slots + 1) + 5) + 1

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelISAChooser
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Load the alphabet, arrays and cell count, and start at cell zero. -/
def setup : Code := .block [
  readFrame 0 62 63 56, readFrame 19 62 63 11, readFrame 21 62 63 48,
  readFrame 28 62 63 49, readFrame 29 62 63 50, readFrame 34 62 63 51,
  readFrame 35 62 63 52, readFrame 36 62 63 53, .constant 1 0, .constant 23 0,
  .constant 20 1, .constant 30 4, .binary .mul 38 0 0, .binary .add 39 38 0]

/-- Score one candidate, including a fresh zero accumulator. -/
def candidate : Code := .seq (.constant 16 0) (pass false binContrib)

/-- Commit the winning candidate by replacing each scaled cache word. -/
def commit : Code := pass true binContrib

/-- Complete finite instruction table after the linked incidence index has been built. -/
def program : Code := .seq setup (assign candidate commit)

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsIdentity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Each live and reference bit read by the identity loop has a representable address. -/
structure IdentityFits (L : Layout) (w : ℕ) : Prop where
  /-- The processor layout permits division by the literal width. -/
  literal : 0 < L.literal
  /-- The flattened physical pin address fits. -/
  live : ∀ i < L.width, livePinAddress L.teams L.literal L.link i < 2^w
  /-- The advised reference array address fits. -/
  reference : ∀ i < L.width, L.starbase+i < 2^w

/-- Equality of the physical live and advised reference words at one genuine position. -/
def pinMatch (L : Layout) (m : Memory w) (i : ℕ) : Prop :=
  m (livePinAddress L.teams L.literal L.link i) = m (L.starbase+i)

/-- The designated team must match its actual pin with the advised pin at every genuine
position. The remaining teams skip this comparison. -/
def IdentityMatches (L : Layout) (m : Memory w) : Prop :=
  L.team = 0 → ∀ i < L.width, pinMatch L m i

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- All physical incident prefixes equal the reference prefix. -/
def BroadcastFrame.Agrees (f : BroadcastFrame) (mem : ℕ → ℕ) : Prop :=
  ∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mem (f.addr v j) = mem (f.addr f.partner j)

/-- Allowance for setup, the one reference copy, and all incident comparisons. -/
def BroadcastFrame.readTicks (f : BroadcastFrame) : ℕ :=
  headerSetup.slots + ((2+f.header*(copyHeaderBit.slots+1)) +
    (2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter

/-- Compute and load the bit at the within-bin ordinal start+cursor. -/
def readBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,.load 32 31]

/-- Reject exactly a nonzero loaded bit, and advance to the next slot on success. -/
def bitStep : Code := .seq readBit (.seq (requireEq 32 0) (.binary .add 23 23 1))

/-- Visit the entire cached interval of the actual physical singleton or packet bank. -/
def bits : Code := .seq (.copy 23 0) (.whileLt 23 15 bitStep)

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchRowFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

def eqWord {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) : Expr ι :=
  (wordLE a b).and (wordLE b a)

theorem eqWord_eval {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) (z : ι → Bool) :
    (eqWord a b).eval z = true ↔ wordValue z a = wordValue z b := by
  simp only [eqWord, StatementCircuit.Expr.eval, wordLE_eval, Bool.and_eq_true, decide_eq_true_eq]
  exact le_antisymm_iff.symm

theorem eqWord_size {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι)
    (ha : ∀ k, (a k).size ≤ 1) (hb : ∀ k, (b k).size ≤ 1) :
    (eqWord a b).size ≤ 30*w+3 := by
  have h := wordLE_size a b (by decide : 1 ≤ 1) ha hb
  have h' := wordLE_size b a (by decide : 1 ≤ 1) hb ha
  simp only [eqWord, StatementCircuit.Expr.size]
  omega

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectoryFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Set the three small constants, load the true public field values, and
compute the squared digit radix and the number of ordered label pairs. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,.constant 2 2,
  readFrame 3 62 63 59, readFrame 4 62 63 60, readFrame 5 62 63 56,
  readFrame 11 62 63 63, .constant 63 7,.binary .add 62 11 63,.load 6 62,
  readFrame 7 62 63 91,.binary .mul 8 5 5,.binary .mul 10 3 3]

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the declaration frame and construct the full public pair directory. -/
def directory : Code := .seq setup pass

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterPaddingLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM Finset

/-- Check the source end, then the destination end, and advance the directory cursor. -/
def pairStep (endpoint : Bool → Code) : Code :=
  .seq (endpoint false) (.seq (endpoint true) (.binary .add 13 13 1))

/-- A runtime loop over the ordered-pair directory in register 5. -/
def forPairs (endpoint : Bool → Code) : Code :=
  .seq (.copy 13 0) (.whileLt 13 5 (pairStep endpoint))

end Cube.Padding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubePowers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubePowers

open VPVNP.BurstRAM

/-- Read the public dimension, alphabet and destination; start at the zeroth power. -/
def setup : Code := .block [readFrame 30 62 63 59,readFrame 31 62 63 60,readFrame 32 62 63 62,
  .constant 33 0,.constant 34 1,.constant 35 1]

/-- Write one power and advance both the number and its position. -/
def step : Code := .block [.binary .add 36 32 33,.store 36 34,
  .binary .mul 34 34 30,.binary .add 33 33 35]

/-- Initialize every divisor used for decoding label coordinates. -/
def install : Code := .seq setup (.whileLt 33 31 step)

end RoutingISA.CubePowers

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportGuess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The public length has already been computed from the owned cell's actual
weighted positions and fixed gadget fields. Registers 22 and 18 are its base and length. -/
def guessSetup : Code := .block [.copy 33 18,.constant 38 1,.constant 39 0,.copy 40 22,.constant 41 0]

/-- Guess the compact report bank once, before the cell's private macro reads it. -/
def guessReports : Code := .seq guessSetup (.whileLt 41 33 guessBody)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionAcross
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}

/-- The actual routing frame for one team in the common physical wiring. -/
def Wiring.transferFrame (G : Wiring R r t d link inner n Edge) (team : Fin (R+1))
    (header dst : ℕ) : BroadcastFrame :=
  ⟨team, R+1, r, G.program.length+t, link, header, dst⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCutCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open VPVNP.VerifierNetwork Word ParseBatchSort Shortening.SeedIntervals

theorem exact_eval (d : CutDescriptor) (r : Result) :
    (expression r).eval (Input.read d) = r.read d := by cases r <;> rfl

theorem safe {d : CutDescriptor} {w : ℕ} (hroom : d.start + d.width < 2^w)
    (hlo : d.lo < 2^w) (hhi : d.hi < 2^w) (r : Result) :
    (expression r).Fits w (Input.read d) := by
  cases r <;> simp only [expression, offset, WidthExpr.Fits, WidthExpr.eval, Op.apply, Input.read] <;> omega

theorem nodes (r : Result) : (expression r).nodes ≤ 11 := by cases r <;> decide

/-- Actual batched descriptor circuit. Sorting and group prefix computation can be spliced
once as `source`, independently of the number of bands read. -/
theorem exists_local_cutFrame {σ Row : Type*} [Fintype σ] [Fintype Row] (w : ℕ)
    (source : Frame σ (Row × Input × Fin w)) :
    ∃ out : Frame σ (Row × Result × Fin w),
      out.size ≤ source.size + 1 + Fintype.card Row * (3300 * (w+1)^2) ∧
      ∀ (x : σ → Bool) (i : Row) (d : CutDescriptor),
        (∀ f, value (fun j => source.eval x (i,f,j)) = f.read d) →
        d.start + d.width < 2^w → d.lo < 2^w → d.hi < 2^w →
        ∀ r, value (fun j => out.eval x (i,r,j)) = r.read d := by
  classical
  let leaf (i : Row × Result) : Frame (Row × Input × Fin w) (Fin w) :=
    ((expression i.2).frame w).subst (Frame.initial (fun f => (i.1,f)))
  obtain ⟨joint, hj, he⟩ := Crossing.exists_parallelFrames leaf
  let names (z : Row × Result × Fin w) : Σ _ : Row × Result, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select names).subst source, ?_, ?_⟩
  · have hl (i : Row × Result) : (leaf i).size ≤ 1100 * (w+1)^2 := by
      simp only [leaf, Frame.subst_size, Frame.initial_size, zero_add]
      exact ((expression i.2).frame_size w).trans (by
        have hn := Nat.mul_le_mul_right (100 * (w+1)^2) (nodes i.2)
        simpa only [← Nat.mul_assoc] using hn)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have hcard : Fintype.card Result = 3 := by decide
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, nsmul_eq_mul] at hsum
    rw [Frame.subst_size, Frame.select_size]
    calc
      _ ≤ source.size + (1 + (Fintype.card Row * 3) * (1100 * (w+1)^2)) :=
        Nat.add_le_add_left (hj.trans (Nat.add_le_add_left hsum 1)) _
      _ = _ := by ring
  · intro x i d hinput hroom hlo hhi r
    let z := fun p : Input × Fin w => source.eval x (i,p)
    have hzin : (fun f => value (fun j => z (f,j))) = Input.read d := funext hinput
    have hfit : (expression r).Fits w (fun f => value (fun j => z (f,j))) := by
      rw [hzin]
      exact safe hroom hlo hhi r
    calc
      _ = value (fun j => ((expression r).frame w).eval z j) := by
        apply congrArg value
        funext j
        simp only [Frame.subst_eval, Frame.select_eval, names, he, leaf]
        congr 1
        funext p
        simp [z]
      _ = (expression r).eval (fun f => value (fun j => z (f,j))) :=
        (expression r).frame_value w z hfit
      _ = r.read d := by rw [hzin, exact_eval]

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

theorem restore {σ : Type*} [Fintype σ] (f : Frame σ (Pins b (w+b))) (x : σ → Bool)
    (π : Equiv.Perm (Fin (2^b))) (v : Fin (2^b) → Fin w → Bool)
    (hw : ∀ i j, f.eval x (i,j) = prepend ((numberWords b).symm (π i)) (v i) j)
    (i : Fin (2^b)) (d : Fin w) :
    (phases b le_rfl f).eval x (i,lowPin b d) = v (π.symm i) d := by
  obtain ⟨τ, ht⟩ := phases_order f x
  have get (l j) : (phases b le_rfl f).eval x (l,j) =
      prepend ((numberWords b).symm (π (τ l))) (v (τ l)) j := (ht l j).trans (hw _ _)
  have hmono : Monotone fun l => π (τ l) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^w) (phases_monotone f x hlm)
    simp only [get, ordinal_of_return, value_encode] at h
    exact h
  have hid := (hmono.strictMono_of_injective (π.injective.comp τ.injective)).eq_id
  have hτ : τ i = π.symm i := π.eq_symm_apply.mpr (congrFun hid i)
  simpa only [prepend_low, hτ] using get i (lowPin b d)

/-- Under a per-bin capacity bound, each query in the original row order receives the
sum of all source weights at its address. Addresses and values may depend on input bits. -/
theorem frame_value (x : Raw b k w → Bool)
    (zero : ∀ u, isQuery x u = true → weightValue x u = 0)
    (fits : ∀ a, bucket (keyValue x) (weightValue x) a < 2^w)
    (i : Fin (2^b)) (query : isQuery x i = true) :
    value (fun j => (frame b k w).eval x (i,j)) =
      bucket (keyValue x) (weightValue x) (keyValue x i) := by
  let first := phases b le_rfl (expanded b k w)
  let s := first.eval x
  obtain ⟨π, hπ⟩ := phases_order (expanded b k w) x
  have wire (l j) : s (l,j) = rawWord x (π l) j := (hπ l j).trans (expanded_eval x _ _)
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  let flag := isQuery x ∘ π
  have key (l : Fin (2^b)) : ks l.val = keyValue x (π l) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, rawWord, keyValue]
  have weight (l : Fin (2^b)) : ws l.val = weightValue x (π l) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, rawWord, weightValue]
  have order : Monotone (fun l : Fin (2^b) => 2*ks l.val + (flag l).toNat) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^(w+b)) (phases_monotone (expanded b k w) x hlm)
    change value (fun j => s (l,j)) / 2^(w+b) ≤ value (fun j => s (m,j)) / 2^(w+b) at h
    simpa only [wire, rawWord, record, bits_key, key, keyValue, flag, Function.comp_apply] using h
  have bins (a : ℕ) : bucket (fun l : Fin (2^b) => ks l.val) (fun l => ws l.val) a =
      bucket (keyValue x) (weightValue x) a := by
    simpa only [Function.comp_def, key, weight] using bucket_perm (keyValue x) (weightValue x) π a
  have hf (j : ℕ) (hj : j < 2^b) : PackedScan.segmentTotal ks ws j < 2^w := by
    let l : Fin (2^b) := ⟨j,hj⟩
    have h := segment_le_bucket ks ws (key_mono _ flag order) l
    rw [bins] at h
    exact lt_of_le_of_lt h (fits _)
  let v := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have ret (l j) : (returnRows b k w).eval x (l,j) =
      prepend ((numberWords b).symm (π l)) (v l) j := by
    rw [returnRows, Frame.subst_eval, returnBlock_eval]
    change prepend (fun d => s (l,ordinalPin k w d)) (v l) j = _
    simp only [wire, rawWord, record_ordinal]
  have returned (j : Fin w) : (frame b k w).eval x (i,j) = v (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π v ret i j
  simp only [returned]
  change value (fun d => (PackedScan.scan _ _ _).eval s (π.symm i,d)) = _
  rw [PackedScan.scan_value _ _ _ s hf (π.symm i)]
  change PackedScan.segmentTotal ks ws (π.symm i).val = _
  have hq : flag (π.symm i) = true := by simpa [flag] using query
  have hz (l : Fin (2^b)) (hl : flag l = true) : ws l.val = 0 := (weight l).trans (zero _ hl)
  rw [segment_eq_bucket ks ws flag order hz _ hq, bins, key, π.apply_symm_apply]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistogramQueries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U Q P σ : Type*} {b k w : ℕ}

/-- Above zero rows the padded size is strictly less than twice the source plus query count. -/
theorem layout_size (U Q : Type*) [Fintype U] [Fintype Q] (h : 0 < Fintype.card U + Fintype.card Q) :
    2^(Nat.clog 2 (Fintype.card U + Fintype.card Q)) < 2*(Fintype.card U + Fintype.card Q) :=
  TeamSorting.padding_lt_twice h

theorem zeroValue : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value, zeroValue w]

theorem key_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    keyValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (ks u) := by
  simp [keyValue, assignment, encode, wordValue]

theorem key_query (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (q : Q) :
    keyValue (assignment e ks vs qs x) (e.symm (.inr (.inl q))) = wordValue x (qs q) := by
  simp [keyValue, assignment, encode, wordValue]

theorem value_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    weightValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (vs u) := by
  simp [weightValue, assignment, encode, wordValue]

theorem value_other (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (o : Q ⊕ P) :
    weightValue (assignment e ks vs qs x) (e.symm (.inr o)) = 0 := by
  cases o <;> simp [weightValue, assignment, encode, StatementCircuit.Expr.eval, zeroValue]

variable [Fintype U] [Fintype Q] [Fintype P]

theorem assignment_bucket (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (a : ℕ) :
    bucket (keyValue (assignment e ks vs qs x)) (weightValue (assignment e ks vs qs x)) a =
      ∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0 := by
  classical
  unfold bucket
  rw [← e.symm.sum_comp (fun i => if keyValue (assignment e ks vs qs x) i = a then
    weightValue (assignment e ks vs qs x) i else 0), Fintype.sum_sum_type]
  simp [key_source, value_source, value_other]

variable [Fintype σ]

/-- Every request reads exactly the sum of source rows at its key. -/
theorem queries_value (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool)
    (fits : ∀ a, (∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0) < 2^w) (q : Q) :
    value (fun j => (queries e ks vs qs).eval x (q,j)) =
      ∑ u, if wordValue x (ks u) = wordValue x (qs q) then wordValue x (vs u) else 0 := by
  let z := assignment e ks vs qs x
  have he : ((Frame.initial id).step (encode e ks vs qs)).eval x = z := by
    have hid : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval id x i
    funext p
    simp [z, assignment, hid]
  have hq : isQuery z (e.symm (.inr (.inl q))) = true := by simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval]
  have hz (l) (hl : isQuery z l = true) : weightValue z l = 0 := by
    obtain ⟨o,rfl⟩ := e.symm.surjective l
    rcases o with u | v
    · simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval] at hl
    · exact value_other _ _ _ _ _ v
  have hf a : bucket (keyValue z) (weightValue z) a < 2^w := (assignment_bucket _ _ _ _ _ _).trans_lt (fits a)
  simp only [queries, Frame.select_eval, Frame.subst_eval, he]
  rw [frame_value z hz hf _ hq, assignment_bucket, key_query]

omit [Fintype U] [Fintype P] in
/-- Charging at most D gates per raw address or payload bit preserves the near-linear gate count. -/
theorem queries_size (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (D : ℕ) (hD : 1 ≤ D)
    (hk : ∀ u j, (ks u j).size ≤ D) (hv : ∀ u j, (vs u j).size ≤ D)
    (hq : ∀ q j, (qs q j).size ≤ D) :
    (queries e ks vs qs).size ≤ 2^b * ((k+1+w)*D + ((w+b)+1+k) +
      b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have hb (p : Raw b k w) : (encode e ks vs qs p).size ≤ D := by
    rcases he : e p.1 with u | q | pad <;> rcases hp : p.2 with i | tag | j <;>
      simp [encode, he, hp, StatementCircuit.Expr.size, hD, hk, hv, hq]
  have hs := Frame.step_size_le (Frame.initial (id : σ → σ)) (encode e ks vs qs) D hb
  simp only [Raw, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Frame.initial_size, zero_add] at hs
  simp only [queries, Frame.select_size, Frame.subst_size]
  exact (Nat.add_le_add hs (frame_size b k w)).trans (by ring_nf; rfl)

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

end PackedHistogram

namespace PackedLookup

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork

variable {U Q P σ : Type*} [Fintype U] [Fintype Q] [Fintype P] [Fintype σ] {b k w : ℕ}

omit [Fintype Q] [Fintype P] [Fintype σ] in
theorem singleton_sum (index : U ↪ Fin (2^k)) (table : U → Fin w → Expr σ)
    (x : σ → Bool) (u : U) :
    (∑ l, if (index l).val = (index u).val then wordValue x (table l) else 0) = wordValue x (table u) := by
  classical
  simp [Fin.val_inj, index.injective.eq_iff]

/-- A valid read returns the addressed table word exactly, independently of all other reads. -/
theorem lookup_value (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) :
    value (fun j => (lookup e index table requests).eval x (q,j)) = wordValue x (table u) := by
  have fits (a : ℕ) : (∑ l, if wordValue x (fixed (index l)) = a then wordValue x (table l) else 0) < 2^w := by
    simp only [fixed_value]
    by_cases h : ∃ v, (index v).val = a
    · obtain ⟨v,rfl⟩ := h
      rw [singleton_sum]
      exact value_lt _
    · have hn (v) : (index v).val ≠ a := fun he => h ⟨v,he⟩
      simp [hn]
  rw [lookup, queries_value _ _ _ _ _ fits]
  simp only [fixed_value, address]
  exact singleton_sum index table x u

/-- The complete Boolean payload is recovered bitwise, including leading zeroes. -/
theorem lookup_bits (e : Fin (2^b) ≃ Rows U Q P) (index : U ↪ Fin (2^k))
    (table : U → Fin w → Expr σ) (requests : Q → Fin k → Expr σ) (x : σ → Bool)
    (q : Q) (u : U) (address : wordValue x (requests q) = (index u).val) (j : Fin w) :
    (lookup e index table requests).eval x (q,j) = (table u j).eval x :=
  congrFun (value_injective w (lookup_value e index table requests x q u address)) j

end PackedLookup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedStableOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

namespace Stable

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

theorem source_size (b k w : ℕ) : (source b k w).size ≤ 1 := by
  have hs := Frame.step_size_le (Frame.initial (id : Input b k w → _)) (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
  simpa [source] using hs

/-- Two shared Batcher sorts and one segmented scan. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 1 + 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.offsetScan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (ret b k w)
  have h₅ := source_size b k w
  change (totals b k w).size ≤ _ at h₃
  simp only [ret, first, Frame.subst_size, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, ret, first, Frame.select_size]
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

theorem source_word (x : Input b k w → Bool) (i : Fin (2^b)) :
    rawWord ((source b k w).eval x) i = code x i := by
  simp [rawWord, source, code, isQuery, tagPin, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

theorem code_rank (x : Input b k w → Bool) (i : Fin (2^b)) :
    value (code x i) / 2^w = 2*key x i*2^b+i.val := by
  have h : value (code x i) = 2^w * (2*key x i*2^b+i.val) + weight x i := by
    simp only [code, record, bits, value_prepend, value, Fin.cons_zero, Fin.cons_succ,
      Bool.toNat_false, zero_mul, zero_add, value_encode, key, weight, pow_succ, pow_add]
    ring
  have hw : weight x i < 2^w := value_lt _
  rw [h, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hw, Nat.add_zero]

theorem prefix_univ {n j : ℕ} (hj : j < n) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range j, f i) = ∑ i : Fin n, if i.val < j then f i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0), ← Finset.sum_filter]
  have he : (Finset.range n).filter (· < j) = Finset.range j := by ext k; simp; omega
  rw [he]

/-- All earlier rows with the same input-dependent key contribute their width, with multiplicity.
Rows of width zero may occupy arbitrary holes in the public ordinal table. -/
theorem frame_value (x : Input b k w → Bool)
    (fits : ∀ a, bucket (key x) (weight x) a < 2^w) (i : Fin (2^b)) :
    value (fun j => (frame b k w).eval x (i,j)) =
      ∑ u : Fin (2^b), if key x u = key x i ∧ u < i then weight x u else 0 := by
  let s := (first b k w).eval x
  let y := (source b k w).eval x
  obtain ⟨π,hπ⟩ := phases_order (expanded b k w) y
  have wire (u j) : s (u,j) = code x (π u) j := by
    rw [show s (u,j) = (phases b le_rfl (expanded b k w)).eval y (u,j) from Frame.subst_eval _ _ _ _,
      hπ, expanded_eval, source_word]
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  have hk (u : Fin (2^b)) : ks u.val = key x (π u) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, code, key]
  have hw (u : Fin (2^b)) : ws u.val = weight x (π u) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, code, weight]
  have rank : Monotone fun u => 2*key x (π u)*2^b+(π u).val := by
    intro u v huv
    have hn := Nat.div_le_div_right (c := 2^w) (phases_monotone (expanded b k w) y huv)
    simpa only [hπ, expanded_eval, y, source_word, code_rank] using hn
  have mono : Monotone (fun u : Fin (2^b) => ks u.val) := by
    intro u v huv
    change ks u.val ≤ ks v.val
    rw [hk,hk]
    have h := rank huv
    change 2*key x (π u)*2^b+(π u).val ≤ 2*key x (π v)*2^b+(π v).val at h
    by_contra! hn
    have h' := Nat.mul_le_mul_right (2^b) (show 2*key x (π v)+1 ≤ 2*key x (π u) by omega)
    rw [Nat.succ_mul] at h'
    have := (π v).isLt
    omega
  have stable (u v : Fin (2^b)) (he : key x (π u) = key x (π v)) : u < v ↔ π u < π v := by
    have weak (l r : Fin (2^b)) (hl : l ≤ r) (eq : key x (π l) = key x (π r)) : π l ≤ π r := by
      have h := rank hl
      change 2*key x (π l)*2^b+(π l).val ≤ 2*key x (π r)*2^b+(π r).val at h
      rw [eq, Nat.add_le_add_iff_left] at h
      exact h
    exact ⟨fun h => lt_of_le_of_ne (weak u v h.le he) (π.injective.ne h.ne),
      fun h => lt_of_not_ge (fun h' => h.not_ge (weak v u h' he.symm))⟩
  have hfit (l : ℕ) (hl : l < 2^b) : PackedScan.segmentTotal ks ws l < 2^w := by
    let u : Fin (2^b) := ⟨l,hl⟩
    have h := segment_le_bucket ks ws mono u
    have bins (a : ℕ) : bucket (fun v : Fin (2^b) => ks v.val) (fun v => ws v.val) a =
        bucket (key x) (weight x) a := by simpa only [hk,hw,Function.comp_def] using bucket_perm (key x) (weight x) π a
    exact h.trans_lt ((bins _).trans_lt (fits _))
  let vals := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have retBits (l j) : (ret b k w).eval x (l,j) = prepend ((numberWords b).symm (π l)) (vals l) j := by
    simp only [ret, Frame.subst_eval, Frame.select_eval]
    have h := congrFun (prepend_map ((totals b k w).withInput.eval s)
      (fun d : Fin b => Sum.inl (l,ordinalPin k w d)) (fun d : Fin w => Sum.inr (l,d))) j
    simpa only [Function.comp_def, Frame.withInput_eval_inl, Frame.withInput_eval_inr, wire, code, record_ordinal] using h
  have returned j : (frame b k w).eval x (i,j) = vals (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π vals retBits i j
  simp only [returned]
  have hsrt (u v : ℕ) (hu : u ≤ v) (hv : v < 2^b) : ks u ≤ ks v :=
    mono (show (⟨u,by omega⟩ : Fin (2^b)) ≤ ⟨v,hv⟩ from hu)
  let l := π.symm i
  change value (fun d => (PackedScan.offsetScan _ _ _).eval s (l,d)) = _
  rw [PackedScan.offsetScan_value _ _ _ s hfit hsrt l]
  change (∑ j ∈ Finset.range l.val, if ks j = ks l.val then ws j else 0) = _
  rw [prefix_univ l.isLt, ← Equiv.sum_comp π (fun u => if key x u = key x i ∧ u < i then weight x u else 0)]
  apply Finset.sum_congr rfl
  intro u _
  have hl : π l = i := π.apply_symm_apply _
  simp only [hk, hw, ← hl]
  by_cases eq : key x (π u) = key x (π l)
  · simp [eq, show (u.val < l.val) ↔ π u < π l from stable u l eq]
  · simp [eq]

end Stable
end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteConsistencyEndpointBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape TeamRAM TeamSite TeamTapeHandoff
open BurstRAM (Word)
variable {Q Γ : Type} {w p r k a m g d : ℕ}

/-- An admitted chunk checked the true read length at every instruction. -/
theorem chunk_bursts {P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)}
    {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)} (run : Chunk P s c es z fin) :
    ∀ e ∈ es, e.action.extra ≤ c.cap.val := by
  induction run with
  | nil => simp
  | cons _ _ _ hb _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact hb
    · exact ih _ ht

/-- The cap survives all genuine physical handoffs and is checked on every real event. -/
theorem endpoint_bursts {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : TeamOpcode.Macros w a}
    {H limit cap : Word w} {f : Frame w r} {rows : List (List (Event w))} {fs : List (Frame w r)}
    (h : EndpointRows P pub lib H limit cap f rows fs) :
    ∀ e ∈ rows.flatten, e.action.extra ≤ cap.val := by
  induction rows generalizing f fs with
  | nil => simp
  | cons es rows ih =>
    cases fs with
    | nil => exact False.elim h
    | cons out fs =>
      intro e he
      rcases List.mem_append.mp he with head | tail
      · have one := h.1
        cases f with
        | accepted elapsed => obtain ⟨rfl,_,_⟩ := one; contradiction
        | live word regs elapsed =>
          obtain ⟨_,pc,z,fin,_,run,_⟩ := one
          exact chunk_bursts run e head
      · exact ih h.2 _ tail

theorem native_choices {T : TeamPrivateTape.Table Q d} {n state tapes bits result u}
    (run : TeamPrivateFragment.Run T n state tapes bits result u) : bits.length ≤ n := by
  induction run with
  | stop => simp
  | one _ _ ih => omega
  | two _ _ _ ih => simpa using ih

theorem at_exit (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (bank : BurstRAM.PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bs : List Bool) (vs : List (Word w))
    {st : TeamOpcode.State w p r} {sg : Sign}
    (go : (out.action (TeamSiteEvents.macros lib fuel) bank).advance bs vs = some (st,sg)) :
    bs.length ≤ max 1 (fuel-1) := by
  cases out with
  | sign b pc => cases bs <;> cases vs <;> first | contradiction | simp
  | native cb =>
    cases cb <;> cases bs with
    | nil => simp
    | cons b bs => cases bs <;> cases vs <;> first | exact le_max_left _ _ | contradiction
  | call j addr len pc =>
    change (if vs.length = (bank.reg len).val then
      ((lib j).eval fuel vs bs).map (fun x => ((⟨pc,bank.reg⟩ : TeamOpcode.State w p r),x)) else none) = some _ at go
    split at go <;> try contradiction
    obtain ⟨out,he,_⟩ := Option.map_eq_some_iff.mp go
    obtain ⟨n,hn,_,_,run,_⟩ := ((lib j).eval_iff ..).mp he
    exact (native_choices run).trans ((show n ≤ fuel-1 by omega).trans (le_max_right _ _))

/-- The actual native clock bounds the exact choice tape of every ordinary or private
instruction on every locally replayed path. -/
theorem local_choice_bounds_pred (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {start : TeamOpcode.State w p r} {es : List (Event w)}
    (path : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) start es) :
    ∀ e ∈ es, e.choices.length ≤ max 1 (fuel-1) := by
  induction es generalizing start with
  | nil => simp
  | cons e es ih =>
    obtain ⟨_,next,go,rest⟩ := path
    intro f hf
    rcases List.mem_cons.mp hf with rfl | ht
    · rw [← TeamOpcode.prepare_action] at go
      exact at_exit lib fuel _ _ _ _ go
    · exact ih rest _ ht

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelDirectoryProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- The complete public label routine, including its own directory initialization. -/
def directoryProgram : Code := .seq program LabelTrial.program

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMSerialize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Load the word array and requested bit width, then compute the flat bit count. -/
def serializeSetup : Code := .block [
  readFrame 48 60 61 41, readFrame 49 60 61 43, readFrame 50 60 61 42,
  readFrame 51 60 61 33, .binary .mul 51 51 49, .constant 52 0, .constant 63 1]

/-- Read every global word and write its low-to-high bits for the residue entry. -/
def serialize : Code := .seq serializeSetup DiagonalTallyUnpack.unpack

/-- The complete local routine for subtotals, global sums, and the Boolean input layout. -/
def complete : Code := .seq stage serialize

variable {w : ℕ}

/-- Contents of the four directory words used by the bit output stage. -/
def serializeFrame (pub : Arg → Word w) (m : Memory w)
    (f : DiagonalTallyUnpack.Frame) (dim : ℕ) : Prop :=
  let a := (pub 0).val
  (m (a+41)).val = f.src ∧ (m (a+42)).val = f.dst ∧ (m (a+43)).val = f.width ∧
    (m (a+33)).val = dim ∧ f.total = dim*f.width

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter

variable {w : ℕ}

theorem resident_congr (f : Frame) (pub : Arg → Word w) (m m' : Memory w)
    (hr : f.resident pub m)
    (he : ∀ j, (pub 0).val+32 ≤ j → j < (pub 0).val+44 → m' j = m j) :
    f.resident pub m' := by
  dsimp [Frame.resident] at *
  repeat' rw [he _ (by omega) (by omega)]
  exact hr

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAEvaluator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM

/-- Only the team holding the matrix pins evaluates the final entry. -/
def leadEntry : Code := .block [
  readFrame 59 62 63 0, .constant 58 0, .ifEq 59 58 DiagonalResidueRAM.stagedReader .nop]

/-- The unit has no private choices. The whole exterior assignment is zero
and the distinguished team's column pin must equal the advised column. -/
def unit : Code := .seq unitLinks checkIdentityPins

/-- Public intervals become physical table entries; each team checks its
unused positions and both relay legs before receiving its local bit inputs. -/
def route : Code := .block [scheduleTable, checkPadding, checkRelays, transmitRanges]

/-- The evaluation path, in order of the concrete read and write dependencies.
The instruction fragments compute epoch placements, cube groups and transmission
intervals, local packet and cell arguments, and the verified occurrence records. -/
def evaluate (epochs groups arguments occurrences : Code) : Code := .block [
  preparePins, epochs, Packing.Directory.ISA.program, groups, route, arguments,
  callOwnedCells, occurrences, DiagonalTallyRAM.complete, leadEntry]

/-- Load the branch word saved by the broadcast scan, then take its unique
branch. The preceding reference scan has already checked the word is Boolean. -/
def select (eval : Code) : Code := .seq (.load 10 9) (.ifEq 10 0 unit eval)

/-- Assemble all fixed code and the public initialization into one word program. -/
def assemble (frame epochs groups arguments occurrences : Code) : Code := .block [
  bootFrame, readLiteralAdvice, frame, readBroadcast, select (evaluate epochs groups arguments occurrences)]

/-- The one physical memory read preceding the branch, including its actual value. -/
def branchRead {w : ℕ} (addr : ℕ) (m : Memory w) : TeamRAM.Event w :=
  ⟨.ordinary (some (addr,none)), [m addr], [], .plus⟩

/-- On the saved broadcast, running the selector amounts to two fixed unsigned
ticks followed by precisely the selected branch. This preserves the full trace,
including every private choice made in the evaluation branch. -/
theorem select_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (eval : Code) (s : Bank w) (m : Memory w)
    (stable : f.Stable (readings s)) {es t mt} :
    Runs pub macros (select eval) s m es t mt ↔
      ∃ rest, es = branchRead f.dst m :: tick w :: rest ∧
        Runs pub macros (if (m f.dst).val = 0 then unit else eval)
          (Function.update s 10 (m f.dst)) m rest t mt := by
  have dst : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have zero : (s 0).val = 0 := stable.1
  have first := Runs.load pub macros 10 9 s m
  rw [dst] at first
  let z := Function.update s 10 (m f.dst)
  have guard : z 10 = z 0 ↔ (m f.dst).val = 0 := by
    simp only [z,Function.update_self,Function.update_of_ne (by decide : (0 : Reg) ≠ 10)]
    rw [←Fin.val_inj,zero]
  constructor
  · intro run
    obtain ⟨u,mu,fs,gs,rfl,load,branch⟩ := Runs.seq_iff.mp run
    obtain ⟨rfl,rfl,rfl⟩ := load.unique_of_deterministic rfl first
    obtain ⟨rest,rfl,body⟩ := CellDispatch.eq_split branch
    exact ⟨rest,rfl,by simpa only [←guard] using body⟩
  · rintro ⟨rest,rfl,run⟩
    exact first.seq (Runs.ifEq (by simpa only [←guard] using run))

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeUnit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

namespace Evaluator

open Pins

/-- The actual physical condition checked on the unit branch. -/
def UnitTest (f : BroadcastFrame) (L : Layout) (m : Memory w) : Prop :=
  (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) ∧ IdentityMatches L m

/-- Charged ticks for the exterior scan and the pin comparison. -/
def unitBudget (f : BroadcastFrame) (L : Layout) : ℕ :=
  f.linkCheckTicks (headerSetup.slots+1) 1 + (pinSetup.slots + 2 + L.width*(1+identityPinStep.slots))

/-- Actual accepting native paths, including the chronological word used by each fetch. -/
def NativeAccepts (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (List Bool) × List (TeamRAM.Event w) //
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m z.1 = some z.2}

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePrepareFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA
open DiagonalResidueRAM

variable {w u k : ℕ}

def registers : Code := .block [
  readField 50 98, readField 53 99, readField 51 100, readField 52 101,
  .copy 48 53, .constant 63 1]

/-- Load the four geometry-frame operands and retain the header pointer. -/
def beginPack : Code := .seq (.publicWord 47 0) registers

/-- Fixed instruction sequence unpacking the entire payload and gathering the query. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- Evaluate the packed Boolean gate table after its physical operands are ready. -/
def stage : Code := .seq prepare evaluate

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeDirectedIntervalPrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Complete native program for the ordered-pair intervals at the beginning of Section 8.2. -/
def prepare : Code := .seq init cablePass

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterSingleton
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The endpoint label codes occupy registers 24 and 25, and 21 holds the interval length.
The product alphabet and singleton bank are read from their physical frame positions. -/
def startSingle : Code := .block [
  readFrame 55 62 63 56,readFrame 56 62 63 88,.constant 59 1,
  .binary .mul 38 24 55,.binary .add 38 38 25,.binary .mul 38 38 21,
  .binary .add 38 38 56,.binary .add 57 38 21]

/-- The native branch uses one private bit per singleton on a diagonal symbol row and
copies the crossing suffix in the same ordinal order on an off-diagonal row. -/
def singleBody : Code := .ifEq 14 15 (.whileLt 38 57 Mode.privateBit.code) (.whileLt 38 57 Mode.crossing.code)

/-- Scatter one classified singleton family into its actual bank interval. -/
def scatterSingle : Code := .seq startSingle singleBody

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamBudgetGuard
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After testing the current word against both limits, subtract it from the
remaining aggregate allowance and advance to the next team. -/
def row : Code := .block [.binary .add 21 3 0,.load 22 21,
  .ifLt 4 22 .reject (.ifLt 5 22 .reject (.block [.binary .sub 5 5 22,.binary .add 0 0 1]))]

/-- Public, memory-preserving check of all the actual team totals. -/
def check : Code := setup.seq (.whileLt 0 2 row)

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Indirect lookup inside the declaration header, whose base is in register 27. -/
def indirect (dst : Reg) (field : Word 8) : Code :=
  .block [.constant 63 field,.binary .add 62 27 63,.load dst 62]

theorem indirect_eval (dst : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (indirect dst f).fixedEval pub z =
      ⟨Function.update (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 27+f.val))
        dst (z.mem (z.reg 27+f.val)),z.mem⟩ := by
  simp (config := {decide := true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

/-- Load all twelve physical input registers, reading the variable declaration fields indirectly. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 7,
  readFrame 3 62 63 59,readFrame 4 62 63 60,readFrame 27 62 63 63,
  readFrame 6 62 63 77,readFrame 9 62 63 85,readFrame 10 62 63 86,
  readFrame 11 62 63 12,readFrame 12 62 63 13,indirect 5 5,indirect 7 1,indirect 8 6]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeHostScatterSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Set the four arithmetic constants, load the thirteen direct frame fields and
read the two declaration fields before reusing register 27 for the bank stride. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 3 3,
  readFrame 4 62 63 6, readFrame 5 62 63 7, readFrame 6 62 63 48,
  readFrame 7 62 63 56, readFrame 8 62 63 58, readFrame 9 62 63 72,
  readFrame 10 62 63 87, readFrame 11 62 63 91, readFrame 12 62 63 88,
  readFrame 27 62 63 63, SharedRows.indirect 24 8, SharedRows.indirect 25 7,
  readFrame 26 62 63 61, readFrame 27 62 63 93, readFrame 28 62 63 94, readFrame 29 62 63 0]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def loadFields : Code := .block [
  readFrame 3 62 63 59, readFrame 4 62 63 60, readFrame 27 62 63 63, readFrame 8 62 63 75,
  readFrame 9 62 63 11, readFrame 10 62 63 48, readFrame 11 62 63 51, readFrame 21 62 63 62,
  readFrame 20 62 63 56, readFrame 17 62 63 61]

def loadHeader : Code := .block [
  SharedRows.indirect 5 5, SharedRows.indirect 6 1, SharedRows.indirect 7 6, SharedRows.indirect 16 7,
  .binary .add 62 21 5, .load 12 62]

def calculate : Code := .block [
  .constant 0 0, .constant 1 1, .constant 15 100, .binary .mul 2 15 15, .binary .mul 2 2 15,
  .binary .mul 14 3 3, .binary .div 18 20 3, .binary .add 19 20 20, .binary .sub 19 19 18,
  .binary .mul 13 16 17, .binary .mul 13 13 18, .binary .mul 13 13 19]

/-- Obtain the actual RAM inputs and form the million-scaled coefficient and the
raw charge `blocks * blockWidth * (alphabet/groups) * (2*alphabet - alphabet/groups)`. -/
def setup : Code := .block [loadFields,loadHeader,calculate]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize one word of the histogram. -/
def initWeight : Code := .block [.binary .add 27 8 20,.store 27 13]

/-- Scale the read width by a million and add it to its symbol's physical word. -/
def addWeight : Code := .block [.binary .mul 26 2 26,.binary .add 27 8 21,
  .load 28 27,.binary .add 28 28 26,.store 27 28]

/-- One output update and cursor advance in a public pass. -/
def Phase.body (p : Phase) : Code := .seq (if p = .init then initWeight else p.readRow.seq addWeight)
    (.binary .add 20 20 1)

/-- Register containing the actual length of a pass. -/
def Phase.boundReg : Phase → Reg | .init => 3 | .shared => 14 | .data => 9

/-- Native scan of a single input interval. -/
def Phase.scan (p : Phase) : Code := .seq (.copy 20 0) (.whileLt 20 p.boundReg p.body)

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupWeightProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- All three histogram passes start from the ordinary allocated input frame. -/
def program : Code := .block [setup,Phase.init.scan,Phase.shared.scan,Phase.data.scan]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentBucketHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Dereference the actual frame and controller using native public-operand and
word-load instructions. No input register contents are required. -/
def setup : Code := .block [readFrame 27 62 63 92,Cube.SharedRows.indirect 2 28,Cube.SharedRows.indirect 3 29,
  Cube.SharedRows.indirect 4 30,Cube.SharedRows.indirect 5 31,Cube.SharedRows.indirect 6 32,Cube.SharedRows.indirect 7 33]

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FragmentBucketProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The same fixed evaluator code reads the real controller, constructs its cell
headers and writes every occupied input interval exactly once. -/
def program : Code := setup.seq (prefixProgram.seq scatter)

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRowsEmission
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Commit the output cursor to the transmission-count field of the common frame. -/
def commit : Code := .block [.publicWord 62 0,.constant 63 13,.binary .add 62 62 63,.store 62 15]

/-- All native instructions needed after the data records have been written. -/
def program : Code := .seq setup (.seq pass commit)

end Cube.SharedRows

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

/-- Start the outer loop at zero and read the alphabet size before forming its square. -/
def setup : Code := .block [.constant 22 0, readFrame 23 62 63 59, .binary .mul 23 23 23]

def loadFields : Code := .block [
  .constant 0 0,.constant 1 1,readFrame 47 62 63 0,readFrame 10 62 63 59,
  readFrame 27 62 63 63,readFrame 50 62 63 77,readFrame 31 62 63 85,readFrame 32 62 63 86,
  SharedRows.indirect 4 5,SharedRows.indirect 34 6]

def decode : Code := .block [
  .binary .div 48 22 10,.binary .mod 49 22 10,.copy 3 48,.binary .add 46 50 48,.load 46 46,
  .binary .mul 36 32 22,.binary .add 36 31 36]

def orderAndShift : Code := .block [
  .ifLt 48 49 (.block [.copy 14 48,.copy 15 49]) (.block [.copy 14 49,.copy 15 48]),
  .ifEq 48 49 (.copy 37 36) (.binary .add 37 36 34)]

/-- Load public fields, decode the owned endpoint first, and open its two streams. -/
def prepare : Code := .seq loadFields (.seq decode orderAndShift)

end Cube.TeamRowPrepare

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddressCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork Function
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

/-- All possible external incidences, ordered by source, destination, then port. -/
abbrev End (m n : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin n

/-- Rows of the stable scan, including a zero-width total marker per cell after each region. -/
abbrev Row (s m n C : ℕ) := ((Fin m ⊕ Fin C) ⊕ (Fin s ⊕ Fin C)) ⊕ (End m n ⊕ Fin C)

/-- Number of slots before power-of-two padding. -/
def count (s m n C : ℕ) : ℕ := ((m+C)+(s+C))+(((m+m)+n)+C)

/-- Static physical order of the entire descriptor batch. -/
def order (s m n C : ℕ) : Row s m n C ≃ Fin (count s m n C) :=
  (((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv).sumCongr
    ((((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr
      (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Public field pins. Site keys and total marker cell keys use static code maps. -/
structure Fields (s m n C d k w : ℕ) (σ : Type*) where
  /-- Hardwired public IDs of the site directory rows. -/
  sites : Fin s ↪ Fin (2^d)
  /-- Cell IDs in the returned total rows. -/
  cells : Fin C ↪ Fin (2^k)
  /-- Dynamic cell placement from the public site directory. -/
  owner : Fin s → Fin k → σ
  /-- Dynamic source, destination, or attachment site pointer. -/
  ptr : End m n → Fin d → σ
  /-- Current physical cable widths, zero for holes. -/
  edgeWidth : Fin m → Fin w → σ
  /-- Private staging length, zero for empty site slots. -/
  auxWidth : Fin s → Fin w → σ
  /-- Width of each argument bundle. -/
  portWidth : Fin n → Fin w → σ

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- One lookup resolves every physical cable and argument endpoint to a cell ID. -/
noncomputable def labels : Frame σ (End m n × Fin k) :=
  PackedLookup.lookup (layout (Fin s) (End m n)) F.sites
    (fun u j => .input (F.owner u j)) (fun e j => .input (F.ptr e j))

/-- If the pointer refers to a given public site, its resolved label is the cell word there. -/
theorem labels_value (x : σ → Bool) (e : End m n) (v : Fin s) (h : value (x ∘ F.ptr e) = (F.sites v).val) :
    value (fun j => (labels F).eval x (e,j)) = value (x ∘ F.owner v) :=
  PackedLookup.lookup_value _ _ _ _ x e v h

abbrev Work (σ : Type*) (m n k : ℕ) := σ ⊕ (End m n × Fin k)

def loc (e : End m n) (j : Fin k) : Expr (Work σ m n k) := .input (.inr (e,j))

def same (e : Fin m) : Expr (Work σ m n k) := OAI.Computability.BorderVNP.ParseRecords.eqWord (loc (.inl (.inl e))) (loc (.inl (.inr e)))

noncomputable def key : Row s m n C → Fin k → Expr (Work σ m n k)
  | .inl (.inl (.inl e)) => loc (.inl (.inl e))
  | .inl (.inr (.inl v)) => fun j => .input (.inl (F.owner v j))
  | .inr (.inl e) => loc e
  | .inl (.inl (.inr c)) | .inl (.inr (.inr c)) | .inr (.inr c) => fixed (F.cells c)

def wt : Row s m n C → Fin w → Expr (Work σ m n k)
  | .inl (.inl (.inl e)), j => (same e).and (.input (.inl (F.edgeWidth e j)))
  | .inl (.inr (.inl v)), j => .input (.inl (F.auxWidth v j))
  | .inr (.inl (.inl (.inl e))), j | .inr (.inl (.inl (.inr e))), j =>
    (same e).not.and (.input (.inl (F.edgeWidth e j)))
  | .inr (.inl (.inr p)), j => .input (.inl (F.portWidth p j))
  | _, _ => .const false

/-- The dynamic public quantities consumed by the weighted scan. -/
structure Data (s m n : ℕ) where
  /-- Resolved endpoint cell IDs. -/
  loc : End m n → ℕ
  /-- Current cell for each site. -/
  owner : Fin s → ℕ
  /-- Active cable widths. -/
  edge : Fin m → ℕ
  /-- Staging region lengths. -/
  aux : Fin s → ℕ
  /-- Supplied argument widths. -/
  port : Fin n → ℕ

/-- Decode the actual input and resolved cell words. -/
noncomputable def data (x : σ → Bool) : Data s m n where
  loc e := value fun j => (labels F).eval x (e,j)
  owner v := value (x ∘ F.owner v)
  edge e := value (x ∘ F.edgeWidth e)
  aux v := value (x ∘ F.auxWidth v)
  port p := value (x ∘ F.portWidth p)

/-- Cell key attached to each scanned row. -/
def Data.address (a : Data s m n) (code : Fin C → ℕ) : Row s m n C → ℕ
  | .inl (.inl (.inl e)) => a.loc (.inl (.inl e))
  | .inl (.inr (.inl v)) => a.owner v
  | .inr (.inl e) => a.loc e
  | .inl (.inl (.inr c)) | .inl (.inr (.inr c)) | .inr (.inr c) => code c

/-- A wire contributes to the private prefix or to both crossing endpoint columns. -/
def Data.weight (a : Data s m n) : Row s m n C → ℕ
  | .inl (.inl (.inl e)) => if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then a.edge e else 0
  | .inl (.inr (.inl v)) => a.aux v
  | .inr (.inl (.inl (.inl e))) | .inr (.inl (.inl (.inr e))) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then 0 else a.edge e
  | .inr (.inl (.inr p)) => a.port p
  | _ => 0

theorem zero_value : ∀ t, value (fun _ : Fin t => false) = 0
  | 0 => rfl
  | t+1 => by simp [value, zero_value t]

theorem key_value (x : σ → Bool) (r : Row s m n C) :
    wordValue ((labels F).withInput.eval x) (key F r) = (data F x).address (fun c => (F.cells c).val) r := by
  rcases r with ((e|c)|(v|c)) | (e|c) <;> simp [key, Data.address, loc, wordValue,data,StatementCircuit.Expr.eval,fixed,Function.comp_def]

theorem same_true (x : σ → Bool) (e : Fin m) :
    (same e).eval ((labels F).withInput.eval x) = true ↔
      (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) := by
  rw [same,OAI.Computability.BorderVNP.ParseRecords.eqWord_eval]
  simp only [wordValue,loc,StatementCircuit.Expr.eval,Frame.withInput_eval_inr,data]

theorem wt_value (x : σ → Bool) (r : Row s m n C) :
    wordValue ((labels F).withInput.eval x) (wt F r) = (data F x).weight r := by
  let y := (labels F).withInput.eval x
  have eqb (e : Fin m) :
      (same e).eval y = decide ((data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e))) :=
    Bool.eq_iff_iff.mpr ((same_true F x e).trans decide_eq_true_iff.symm)
  have mask (b : Bool) (z : Fin w → Bool) : value (fun i => b && z i) = if b then value z else 0 := by
    cases b <;> simp [zero_value]
  rcases r with ((e|c)|(v|c)) | (((e|e)|p)|c)
  all_goals try (simp [wt,Data.weight,wordValue,StatementCircuit.Expr.eval,zero_value,data,Function.comp_def]; done)
  all_goals
    change wordValue y _ = _
    simp only [wt, Data.weight, wordValue, StatementCircuit.Expr.eval,eqb,mask]
    by_cases h : (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) <;>
      simp [h]
  all_goals simp [y,data,Function.comp_def]

abbrev B (s m n C : ℕ) := Nat.clog 2 (count s m n C)

/-- The ordinal of each real row after adding zero-width power-of-two padding. -/
def slot (r : Row s m n C) : Fin (2^B s m n C) :=
  Fin.castLE (Nat.le_pow_clog (by decide) _) (order s m n C r)

noncomputable def raw (ij : Stable.Input (B s m n C) k w) : Expr (Work σ m n k) :=
  if h : ij.1.val < count s m n C then
    let r := (order s m n C).symm ⟨ij.1.val,h⟩
    ij.2.elim (key F r) (wt F r)
  else .const false

noncomputable def source : Frame σ (Stable.Input (B s m n C) k w) :=
  (labels F).withInput.step (raw F)

/-- Full Boolean circuit producing absolute compact start addresses and all region endpoints. -/
noncomputable def frame : Frame σ (Row s m n C × Fin w) :=
  ((Stable.frame (B s m n C) k w).subst (source F)).select (fun rj => (slot rj.1,rj.2))

theorem raw_key (x : σ → Bool) (r : Row s m n C) :
    Stable.key ((source F).eval x) (slot r) = (data F x).address (fun c => (F.cells c).val) r := by
  have hx := (order s m n C r).isLt
  simp only [Stable.key,source,Frame.step_eval,slot,raw,Fin.val_castLE,hx,dite_true,
    Fin.eta,Equiv.symm_apply_apply,Sum.elim_inl]
  exact key_value F x r

theorem raw_wt (x : σ → Bool) (r : Row s m n C) :
    Stable.weight ((source F).eval x) (slot r) = (data F x).weight r := by
  have hx := (order s m n C r).isLt
  simp only [Stable.weight,source,Frame.step_eval,slot,raw,Fin.val_castLE,hx,dite_true,
    Fin.eta,Equiv.symm_apply_apply,Sum.elim_inr]
  exact wt_value F x r

theorem sum_rows (x : σ → Bool) (pick : Fin (2^B s m n C) → Prop) [DecidablePred pick] :
    (∑ i, if pick i then Stable.weight ((source F).eval x) i else 0) =
      ∑ r : Row s m n C, if pick (slot r) then (data F x).weight r else 0 := by
  symm
  apply Fintype.sum_of_injective slot (fun _ _ h => (order s m n C).injective (Fin.ext (congrArg (fun u : Fin (2^B s m n C) => u.val) h)))
  · intro i hi
    have hn : ¬i.val < count s m n C := fun h => hi ⟨(order s m n C).symm ⟨i.val,h⟩,by
      apply Fin.ext; simp [slot]⟩
    simp [Stable.weight,source,raw,hn,StatementCircuit.Expr.eval,zero_value]
  · intro r
    rw [raw_wt]

/-- Each address word is the exact sum of earlier physical widths in that cell. -/
theorem frame_value (x : σ → Bool)
    (fit : ∀ v, (∑ r : Row s m n C, if (data F x).address (fun c => (F.cells c).val) r = v
      then (data F x).weight r else 0) < 2^w) (r : Row s m n C) :
    value (fun j => (frame F).eval x (r,j)) = ∑ t : Row s m n C,
      if (data F x).address (fun c => (F.cells c).val) t = (data F x).address (fun c => (F.cells c).val) r ∧
        order s m n C t < order s m n C r then (data F x).weight t else 0 := by
  let y := (source F).eval x
  have hf (v : ℕ) : bucket (Stable.key y) (Stable.weight y) v < 2^w := by
    unfold bucket
    rw [sum_rows F x (fun i => Stable.key y i = v)]
    simpa only [y,raw_key] using fit v
  simp only [frame,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y hf, sum_rows F x (fun t => Stable.key y t = Stable.key y (slot r) ∧ t < slot r)]
  simp only [y,raw_key]
  rfl

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddressPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddressCircuit CellAddresses ParseBatchSort Function

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Sparse raw input fields for the given branch, with zero widths in all unused rows. -/
structure Represents (x : σ → Bool) : Prop where
  /-- A placed site stores its current cell. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Each live source pointer names the actual source. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Each live destination pointer names the actual destination. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- A live port names the site to which it is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- The physical cable width register. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- The per-site staging width. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- The port width register. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Reserved cable holes have no live lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Reserved site holes have no staging words. -/
  stageHole : ∀ i, i ∉ Set.range siteID → value (x ∘ F.auxWidth i) = 0
  /-- Reserved port holes have no supplied bits. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

variable {x : σ → Bool}

theorem srcKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inl (edgeID e))) = (F.cells (cell (N.src e))).val :=
  (labels_value F x _ _ (h.src e)).trans (h.owner _)

theorem dstKey (h : Represents N cell aux siteID edgeID portID F x) (e : N.Edge) :
    (data F x).loc (.inl (.inr (edgeID e))) = (F.cells (cell (N.dst e))).val :=
  (labels_value F x _ _ (h.dst e)).trans (h.owner _)

theorem portKey (h : Represents N cell aux siteID edgeID portID F x) (p : P) :
    (data F x).loc (.inr (portID p)) = (F.cells (cell (N.attach p))).val :=
  (labels_value F x _ _ (h.attach p)).trans (h.owner _)

variable (c : Fin C)

/-- The three kinds of live local word, ordered by their region in the bank. -/
abbrev Local := (N.InsideEdge cell c ⊕ {v : N.Site // cell v = c}) ⊕ Supplied N cell c

/-- The physical bit width of a local row. -/
def localWidth : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (fun e => N.width e.val) (fun v => aux v.val)) (suppliedWidth N cell c)

/-- Every local row occurs once in the static sparse address circuit. -/
noncomputable def localRow : Local N cell c ↪ Row s m n C :=
  (((((Embedding.subtype _).trans edgeID).trans Embedding.inl).sumMap
    (((Embedding.subtype _).trans siteID).trans Embedding.inl)).sumMap
    (((OAI.Computability.BorderVNP.Packing.CellAddresses.endRow N cell c edgeID).sumMap ((Embedding.subtype _).trans portID)).trans Embedding.inl))

omit [Fintype σ] in
theorem code_ne {u v : Fin C} (hn : u ≠ v) : (F.cells u).val ≠ (F.cells v).val :=
  fun h => hn (F.cells.injective (Fin.ext h))

theorem sourceRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) = c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inl (edgeID e.val.val)))) := by
  simp [localRow,OAI.Computability.BorderVNP.Packing.CellAddresses.endRow,hs]

theorem destRow (e : Boundary N cell c) (hs : cell (N.src e.val.val) ≠ c) :
    localRow N cell siteID edgeID portID c (.inr (.inl e)) = .inr (.inl (.inl (.inr (edgeID e.val.val)))) := by
  simp [localRow,OAI.Computability.BorderVNP.Packing.CellAddresses.endRow,hs]

theorem row_key_width (h : Represents N cell aux siteID edgeID portID F x) (u : Local N cell c) :
    (data F x).address (fun v => (F.cells v).val) (localRow N cell siteID edgeID portID c u) = (F.cells c).val ∧
    (data F x).weight (localRow N cell siteID edgeID portID c u) = localWidth N cell aux c u := by
  rcases u with (e|v) | (e|p)
  · change (data F x).loc (.inl (.inl (edgeID e.val))) = _ ∧
      (if (data F x).loc (.inl (.inl (edgeID e.val))) = (data F x).loc (.inl (.inr (edgeID e.val)))
        then (data F x).edge (edgeID e.val) else 0) = _
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      e.property.1,e.property.2,ite_eq_left rfl]
    exact ⟨rfl,h.edge _⟩
  · exact ⟨(h.owner _).trans (congrArg (fun t => (F.cells t).val) v.property),h.stage _⟩
  · rcases e.property with hs | hd
    · rw [sourceRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hs,h.edge _⟩
    · have hs : cell (N.src e.val.val) ≠ c := fun eqn => e.val.property (eqn.trans hd.symm)
      rw [destRow N cell siteID edgeID portID c e hs]
      simp only [Data.address,Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,code_ne F e.val.property,ite_false]
      exact ⟨congrArg (fun t => (F.cells t).val) hd,h.edge _⟩
  · exact ⟨(portKey N cell aux siteID edgeID portID F h _).trans (congrArg (fun t => (F.cells t).val) p.property), h.port _⟩

theorem covered (h : Represents N cell aux siteID edgeID portID F x) (t : Row s m n C)
    (ht : (data F x).weight t ≠ 0) : ∃ c, t ∈ Set.range (localRow N cell siteID edgeID portID c) := by
  rcases t with ((i|v)|(u|v)) | (((i|i)|p)|v)
  all_goals try (exact (ht rfl).elim)
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact ⟨cell (N.src e),.inl (.inl ⟨e,rfl,eqn.symm⟩),rfl⟩
    · have hn := code_ne F eqn
      exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,hn])).elim
  · have hr : u ∈ Set.range siteID := by
      by_contra hn
      exact ht (h.stageHole u hn)
    obtain ⟨v,rfl⟩ := hr
    exact ⟨cell v,.inl (.inr ⟨v,rfl⟩),rfl⟩
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.src e),.inr (.inl ⟨⟨e,eqn⟩,.inl rfl⟩),?_⟩
      simp [localRow,OAI.Computability.BorderVNP.Packing.CellAddresses.endRow]
  · have hr : i ∈ Set.range edgeID := by
      by_contra hn
      exact ht (by simp [Data.weight,show (data F x).edge i = 0 from h.edgeHole i hn])
    obtain ⟨e,rfl⟩ := hr
    by_cases eqn : cell (N.src e) = cell (N.dst e)
    · exact (ht (by simp [Data.weight,srcKey N cell aux siteID edgeID portID F h,
        dstKey N cell aux siteID edgeID portID F h,eqn])).elim
    · refine ⟨cell (N.dst e),.inr (.inl ⟨⟨e,eqn⟩,.inr rfl⟩),?_⟩
      simp [localRow,OAI.Computability.BorderVNP.Packing.CellAddresses.endRow,eqn]
  · have hr : p ∈ Set.range portID := by
      by_contra hn
      exact ht (h.portHole p hn)
    obtain ⟨p,rfl⟩ := hr
    exact ⟨cell (N.attach p),.inr (.inr ⟨p,rfl⟩),rfl⟩

variable [Fintype P]

/-- Reindex the circuit's positive-width rows in one cell by the actual network words there. -/
theorem physical_sum (h : Represents N cell aux siteID edgeID portID F x) (pick : Row s m n C → Prop)
    [DecidablePred pick] :
    (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val ∧ pick r
      then (data F x).weight r else 0) =
    ∑ u : Local N cell c, if pick (localRow N cell siteID edgeID portID c u) then localWidth N cell aux c u else 0 := by
  symm
  let row := localRow N cell siteID edgeID portID c
  apply Fintype.sum_of_injective row row.injective
  · intro t hnot
    by_cases hz : (data F x).weight t = 0
    · simp [hz]
    obtain ⟨c',u,rfl⟩ := covered N cell aux siteID edgeID portID F h t hz
    have hne : c' ≠ c := fun he => by subst c'; exact hnot ⟨u,rfl⟩
    have hk := (row_key_width N cell aux siteID edgeID portID F c' h u).1
    simp [hk, code_ne F hne]
  · intro u
    obtain ⟨hk,hw⟩ := row_key_width N cell aux siteID edgeID portID F c h u
    simp [row,hk,hw]

/-- Total bit count in the compact cell stack, before any padding. -/
theorem sum_width : (∑ u : Local N cell c, localWidth N cell aux c u) =
    guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  simp only [guessedSize,siteSize,suppliedSize,Fintype.sum_sum_type,localWidth,Sum.elim_inl,Sum.elim_inr]
  congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The actual scan computes the prefix of the compact physical bits in this cell.
Only the capacity of the actual live cell banks has to fit the machine word. -/
theorem physical_prefix (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (r : Row s m n C) (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      ∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
        then localWidth N cell aux c u else 0 := by
  have hf (t : ℕ) : (∑ r : Row s m n C, if (data F x).address (fun v => (F.cells v).val) r = t
      then (data F x).weight r else 0) < 2^w := by
    by_cases hn : ∃ c, (F.cells c).val = t
    · obtain ⟨v,rfl⟩ := hn
      have heq := physical_sum N cell aux siteID edgeID portID F v h (fun _ => True)
      simp only [and_true,ite_true,sum_width] at heq
      rw [heq]
      exact fit v
    · have zero (r : Row s m n C) :
          (if (data F x).address (fun v => (F.cells v).val) r = t then (data F x).weight r else 0) = 0 := by
        by_cases hz : (data F x).weight r = 0
        · simp [hz]
        obtain ⟨v,u,rfl⟩ := covered N cell aux siteID edgeID portID F h r hz
        simp [(row_key_width N cell aux siteID edgeID portID F v h u).1,show (F.cells v).val ≠ t from fun hh => hn ⟨v,hh⟩]
      simp [zero]
  rw [frame_value F x hf,hr]
  exact physical_sum N cell aux siteID edgeID portID F c h (fun t => order s m n C t < order s m n C r)

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddressCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Gate count for the site-ID lookup in the cell-placement directory. -/
def labelBound (s m n d k : ℕ) :=
  let h := Nat.clog 2 (s+((m+m)+n))
  2^h * ((d+1+k) + ((k+h)+1+d) +
    h^2*(24*((k+h)+1+d)+1) + k*(60*d+16*k+33) + h^2*(24*(k+h)+1))

/-- Including the final address sort, scan, and permutation restoring row order. -/
def gateBound (s m n C d k w : ℕ) :=
  let b := Nat.clog 2 (count s m n C)
  labelBound s m n d k + 1 + 2^b * ((k+w)*(30*k+8) + ((w+b)+1+k) +
    b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1))

/-- Site lookup is linear in padded row count times a polynomial in the address widths. -/
theorem labels_size : (labels F).size ≤ labelBound s m n d k := by
  have h := queries_size (layout (Fin s) (End m n)) (fun u => fixed (F.sites u))
    (fun u j => .input (F.owner u j)) (fun e j => .input (F.ptr e j)) 1 (by decide)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [labels,PackedLookup.lookup,labelBound,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one] using h

/-- The compiled circuit computes all offsets together within its linear-times-polylog budget. -/
theorem frame_size : (frame F).size ≤ gateBound s m n C d k w := by
  let b := Nat.clog 2 (count s m n C)
  have ke (r : Row s m n C) (j : Fin k) : (key F r j).size ≤ 1 := by
    rcases r with ((e|c)|(v|c))|(e|c) <;> exact le_rfl
  have se (e : Fin m) : (same (σ := σ) (n := n) (k := k) e).size ≤ 30*k+3 :=
    OAI.Computability.BorderVNP.ParseRecords.eqWord_size _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  have we (r : Row s m n C) (j : Fin w) : (wt F r j).size ≤ 30*k+8 := by
    rcases r with ((e|c)|(v|c))|(((e|e)|p)|c) <;> simp only [wt,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := se e; omega)
  have raw_size (ij : Stable.Input b k w) : (raw F ij).size ≤ 30*k+8 := by
    unfold raw
    split
    · rcases ij with ⟨u,j|j⟩
      · exact (ke _ j).trans (by omega)
      · exact we _ j
    · change 1 ≤ 30*k+8
      omega
  have h := Frame.step_size_le (labels F).withInput (raw F) _ raw_size
  simp only [Stable.Input,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Frame.withInput_size] at h
  change (source F).size ≤ (labels F).size + 2^b*(k+w)*(30*k+8) at h
  rw [frame,Frame.select_size,Frame.subst_size]
  exact (Nat.add_le_add (h.trans (Nat.add_le_add_right (labels_size F) _)) (Stable.frame_size b k w)).trans
    (by dsimp only [gateBound,b]; ring_nf; rfl)

end Packing.CellAddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableTriples
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w b : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

def pad {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) : Fin b → Expr ι :=
  fun j => OAI.Computability.BorderVNP.Packing.extend (.const false) xs (b-a) (Fin.cast (by omega) j)

theorem pad_value {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) (x : ι → Bool) :
    wordValue x (pad h xs) = wordValue x xs := by
  have castValue (v : ℕ) (eq : b = a+v) :
      wordValue x (fun j : Fin b => OAI.Computability.BorderVNP.Packing.extend (.const false) xs v (Fin.cast eq j)) = wordValue x xs := by
    subst b
    have eq := OAI.Computability.BorderVNP.Packing.extend_map (fun e : Expr ι => e.eval x) (.const false) xs v
    change value ((fun e : Expr ι => e.eval x) ∘ OAI.Computability.BorderVNP.Packing.extend (.const false) xs v) = _
    rw [eq]
    exact OAI.Computability.BorderVNP.Packing.extend_value _ _
  exact castValue (b-a) (by omega)

theorem pad_size {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι)
    (hs : ∀ j, (xs j).size = 1) (j : Fin b) : (pad h xs j).size = 1 := by
  have eq := OAI.Computability.BorderVNP.Packing.extend_map (fun e : Expr ι => e.size) (.const false) xs (b-a)
  have one : (fun e : Expr ι => e.size) ∘ xs = fun _ => 1 := funext hs
  rw [one] at eq
  have all (v : ℕ) (j : Fin (a+v)) : OAI.Computability.BorderVNP.Packing.extend 1 (fun _ : Fin a => (1 : ℕ)) v j = 1 := by
    induction v with
    | zero => rfl
    | succ v ih => exact Fin.cases rfl ih j
  exact (congrFun eq _).trans (all ..)

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM TeamContraction
open scoped BigOperators Classical

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The body selected by the word actually read at the first position of the saved prefix. -/
def selected (f : BroadcastFrame) (eval : Code) (m : Memory w) : Code :=
  if (m f.dst).val = 0 then unit else eval

/-- The actual two unsigned dispatch events followed by the original branch history. -/
def dispatchEvents (f : BroadcastFrame) (m : Memory w) (es : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) := branchRead f.dst m :: tick w :: es

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPopulation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Crossing ParseBatchSort PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped BigOperators

variable {U σ : Type*} {A : Type} {k w : ℕ}

variable (p : Pins U σ k w)

theorem zeroValue : ∀ v, value (fun _ : Fin v => false) = 0
  | 0 => rfl
  | v+1 => by simp [value, zeroValue v]

theorem weight_value (x : σ → Bool) (u : U) :
    wordValue x (weight p u) = if x (p.active u) then value (x ∘ p.width u) else 0 := by
  cases h : x (p.active u) <;> simp [weight,wordValue,StatementCircuit.Expr.eval,h,
    Function.comp_def,zeroValue]

variable [Fintype U] [Fintype A] [Fintype σ]

/-- The sorting width is logarithmic in the number of real rows and legal bins.
Only the linear prefactor depends directly on that row count. -/
theorem frame_size (code : A ↪ Fin (2^k)) :
    let n := Fintype.card U + Fintype.card A
    (frame p code).size ≤ 2*(n+1)*laneCost (Nat.clog 2 n) k w := by
  intro n
  have pad : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
    by_cases hn : n = 0
    · simp [hn]
    · have := layout_size U A (Nat.pos_of_ne_zero hn)
      change 2^(Nat.clog 2 n) < 2*n at this
      omega
  exact (queries_size (layout U A) (fun u j => .input (p.key u j)) (weight p)
    (fun a => fixed (code a)) 3 (by decide) (fun _ _ => by change 1 ≤ 3; decide)
    (fun _ _ => le_rfl) (fun _ _ => by change 1 ≤ 3; decide)).trans (Nat.mul_le_mul_right _ pad)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ U) (code : A ↪ Fin (2^k)) (x : σ → Bool)

omit [Fintype A] [Fintype σ] in
theorem bucket_eq (h : Represents p N bin slot code x) (t : ℕ) :
    (∑ u, if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0) =
      ∑ e, if (bin e).any (fun a => decide ((code a).val = t)) then N.width e else 0 := by
  classical
  let g (u : U) := if wordValue x (fun j => .input (p.key u j)) = t then wordValue x (weight p u) else 0
  change ∑ u, g u = _
  rw [← Finset.sum_subset (s₁ := Finset.univ.map slot) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := g) (by
      intro u _ hu
      have hr : u ∉ Set.range slot := by simpa using hu
      simp [g, weight_value, h.absent u hr])]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro e _
  cases hb : bin e with
  | none => simp [g,weight_value,h.active,hb]
  | some a =>
    have hk : wordValue x (fun j => .input (p.key (slot e) j)) = (code a).val := h.address e a hb
    simp [g,weight_value,h.active,hb,hk,h.width e a hb]

/-- Every output word equals the bin's integral population in the interval allocator.
The word-fit hypothesis only concerns legal bins. It permits unused numerical keys
and arbitrary stale data at every inactive slot. -/
theorem frame_count (h : Represents p N bin slot code x)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : A) :
    value (fun j => (frame p code).eval x (a,j)) = SeedIntervals.count N bin a := by
  classical
  let ks (u : U) (j : Fin k) : Expr σ := .input (p.key u j)
  have atCode (b : A) :
      (∑ u, if wordValue x (ks u) = (code b).val then wordValue x (weight p u) else 0) =
        SeedIntervals.count N bin b := by
    rw [SeedIntervals.count_eq_sum, bucket_eq p N bin slot code x h]
    apply Finset.sum_congr rfl
    intro e _
    cases he : bin e <;> simp [Fin.val_inj, code.injective.eq_iff]
  have hf (t : ℕ) : (∑ u, if wordValue x (ks u) = t then wordValue x (weight p u) else 0) < 2^w := by
    by_cases ht : ∃ b, (code b).val = t
    · obtain ⟨b,rfl⟩ := ht
      exact (atCode b).trans_lt (fits b)
    · rw [bucket_eq p N bin slot code x h]
      have hz (e : N.Edge) : (bin e).any (fun a => decide ((code a).val = t)) = false := by
        cases bin e with
        | none => rfl
        | some a => simp [show (code a).val ≠ t from fun eq => ht ⟨a,eq⟩]
      simp [hz]
  rw [frame, queries_value _ _ _ _ _ hf, fixed_value]
  exact atCode a

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end


