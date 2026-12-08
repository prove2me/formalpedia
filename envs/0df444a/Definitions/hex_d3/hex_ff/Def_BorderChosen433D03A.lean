-- Prove2me | Definitions.hex_d3.hex_ff.Def_BorderChosen433D03A
-- name    : BorderChosen433D03A
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:48:01.395906+00:00
-- url     : https://prove2.me/theorems/d3ff8350-d5aa-5154-8288-738c9c6a7d7b
-- title:
--   Cell addresses and encoded work for inherited layers
-- statement:
--   These definitions specify how a layer places the cells, reports and cable endpoints in its input and output arrays. The encoded work records the port addresses, routing words, birth operands, scalar bounds and storage required for the seed and the bottom round. Adapted from OpenAI’s Lean proofs under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedInheritedWorkRound.lean

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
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
-- OAI.Computability.BorderVNP.PackedCellAddressStarts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddresses CellAddressCircuit ParseBatchSort Function

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) (c : Fin C)

omit [Fintype P] in
theorem guessOrd (e : N.InsideEdge cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inl e)))).val = (edgeID e.val).val := rfl

omit [Fintype P] in
theorem siteOrd (v : {v : N.Site // cell v = c}) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inr v)))).val =
      (m+C)+(siteID v.val).val := rfl

omit [Fintype P] in
theorem suppliedOrd (u : Supplied N cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inr u))).val =
      ((m+C)+(s+C)) + suppliedRow N cell c edgeID portID u := by cases u <;> rfl

/-- Canonical address of a private wire, site staging slab, or supplied word. -/
noncomputable def absolute : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (CellSlabs.start (guessedRow N cell c edgeID) (fun e => N.width e.val))
    (siteBase N cell c siteID aux))
    (fun u => externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u)

theorem prefix_eq (r : Row s m n C) :
    (∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
      then localWidth N cell aux c u else 0) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fin.lt_def,guessOrd,siteOrd,suppliedOrd,localWidth,Sum.elim_inl,Sum.elim_inr]

theorem prior (r : Row s m n C) {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) :=
  (physical_prefix N cell aux siteID edgeID portID F c h fit r hr).trans (prefix_eq N cell aux siteID edgeID portID c r)

variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit in
/-- Every live physical wire, site and port receives its exact absolute bank start. -/
theorem frame_absolute (u : Local N cell c) :
    value (fun j => (frame F).eval x (localRow N cell siteID edgeID portID c u,j)) =
      absolute N cell aux siteID edgeID portID c u := by
  rw [prior N cell aux siteID edgeID portID F c _ h fit (row_key_width N cell aux siteID edgeID portID F c h u).1]
  rcases u with (e|v)|p
  · rw [guessOrd]
    have noSite (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    simp only [noSite,noSup,ite_false,Finset.sum_const_zero,add_zero]
    rfl
  · rw [siteOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < (m+C)+(siteID v.val).val := by have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (m+C)+(siteID v.val).val := by
      have := (siteID v.val).isLt; omega
    simp only [old,ite_true,noSup,ite_false,Finset.sum_const_zero,add_zero,Nat.add_lt_add_iff_left]
    change _ = guessedSize N cell c + _
    congr 1
    · exact congrArg (fun t => Finset.sum t _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    · unfold CellSlabs.start
      apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro t _
      rfl
  · rw [suppliedOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (siteID v.val).isLt; omega
    simp only [old,vs,ite_true,Nat.add_lt_add_iff_left,absolute,Sum.elim_inr,externalBase,CellSlabs.start,siteSize,guessedSize]
    congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- Marker rows after the internal wires, after the private staging words, and after the supplied ports. -/
def marker : Fin 3 → Fin C → Row s m n C
  | 0, c => .inl (.inl (.inr c))
  | 1, c => .inl (.inr (.inr c))
  | 2, c => .inr (.inr c)

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddressViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Wire and port starts, then staging slab starts and the three per-cell region ends. -/
abbrev View (s m n C : ℕ) := End m n ⊕ (Fin s ⊕ (Fin 3 × Fin C))

abbrev Join (s m n C k w : ℕ) := (Row s m n C × Fin w) ⊕ (End m n × Fin k)

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

noncomputable def joined : Frame σ (Join s m n C k w) :=
  parallelFrame (CellAddressCircuit.frame F) (labels F)

def equalCells (e : Fin m) : Expr (Join s m n C k w) :=
  OAI.Computability.BorderVNP.ParseRecords.eqWord (fun j => .input (.inr (.inl (.inl e),j))) (fun j => .input (.inr (.inl (.inr e),j)))

def read (r : Row s m n C) (b : Fin w) : Expr (Join s m n C k w) := .input (.inl (r,b))

def endpoint (e : Fin m) (side : Fin m ⊕ Fin m) (b : Fin w) : Expr (Join s m n C k w) :=
  mux (equalCells e) (read (.inl (.inl (.inl e))) b) (read (.inr (.inl (.inl side))) b)

def select : View s m n C × Fin w → Expr (Join s m n C k w)
  | (.inl (.inl (.inl e)),b) => endpoint e (.inl e) b
  | (.inl (.inl (.inr e)),b) => endpoint e (.inr e) b
  | (.inl (.inr p),b) => read (.inr (.inl (.inr p))) b
  | (.inr (.inl v),b) => read (.inl (.inr (.inl v))) b
  | (.inr (.inr (region,c)),b) => read (marker region c) b

/-- The public output frame used to relocate the site-local sparse row records. -/
noncomputable def frame : Frame σ (View s m n C × Fin w) := (joined F).step select

/-- Actual scan row selected by the resolved endpoint labels. -/
def row (a : Data s m n) : View s m n C → Row s m n C
  | .inl (.inl (.inl e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inl e)))
  | .inl (.inl (.inr e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inr e)))
  | .inl (.inr p) => .inr (.inl (.inr p))
  | .inr (.inl v) => .inl (.inr (.inl v))
  | .inr (.inr (region,c)) => marker region c

/-- Every view returns the corresponding physical prefix, sharing internal addresses at both ends. -/
theorem frame_eval (x : σ → Bool) (v : View s m n C) (b : Fin w) :
    (frame F).eval x (v,b) = (CellAddressCircuit.frame F).eval x (row (data F x) v,b) := by
  have he (e : Fin m) :
      (equalCells e).eval ((joined F).eval x) = true ↔
        (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) := by
    rw [equalCells,OAI.Computability.BorderVNP.ParseRecords.eqWord_eval]
    simp only [wordValue,StatementCircuit.Expr.eval,joined,parallelFrame_eval_inr,data]
  rcases v with ((e|e)|p)|(v|⟨r,c⟩)
  all_goals try (simp [frame,select,read,joined,row,StatementCircuit.Expr.eval]; done)
  all_goals
    simp only [frame,Frame.step_eval,select,endpoint,mux_eval,he,row]
    split <;> simp [*,read,joined,StatementCircuit.Expr.eval]

/-- Both joint frames, and one local word comparator and multiplexer per returned bit. -/
theorem frame_size :
    (frame F).size ≤ gateBound s m n C d k w + labelBound s m n d k +
      Fintype.card (View s m n C)*w*(60*k+16) := by
  have he (e : Fin m) : (equalCells (s := s) (n := n) (C := C) (k := k) (w := w) e).size ≤ 30*k+3 :=
    OAI.Computability.BorderVNP.ParseRecords.eqWord_size _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  have bound (ij : View s m n C × Fin w) : (select (k := k) ij).size ≤ 60*k+16 := by
    rcases ij with ⟨((e|e)|p)|(v|⟨r,c⟩),b⟩
    all_goals simp only [select,endpoint,mux,read,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he e; omega)
  have h := Frame.step_size_le (joined F) select _ bound
  simp only [joined,parallelFrame_size,Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add (CellAddressCircuit.frame_size F) (labels_size F)) _)

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddressOutputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressPhysical ParseBatchSort CellAddressCircuit

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The port-view column gives the absolute position of its attached supplied word. -/
theorem port_value (p : P) :
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
      portBase N cell (cell (N.attach p)) edgeID portID aux ⟨N.attach p,rfl⟩ ⟨p,rfl⟩ := by
  simp only [frame_eval,row]
  apply (frame_absolute N cell aux siteID edgeID portID F (cell (N.attach p)) h fit (.inr (.inr ⟨p,rfl⟩))).trans
  simp only [absolute,Sum.elim_inr,portBase,CellSlabs.start]
  congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The source sees the unique private cable word or its own crossing endpoint. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
      wireBase N cell (cell (N.src e)) edgeID portID aux ⟨N.src e,rfl⟩ ⟨e,.inl rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [OAI.Computability.BorderVNP.Packing.CellAddressPhysical.srcKey N cell aux siteID edgeID portID F h, OAI.Computability.BorderVNP.Packing.CellAddressPhysical.dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,rfl,hs.symm⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.src e)) := ⟨⟨e,hs⟩,.inl rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [OAI.Computability.BorderVNP.Packing.CellAddressPhysical.sourceRow N cell siteID edgeID portID _ u rfl] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The destination sees precisely the same compact private word in the internal case. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
      wireBase N cell (cell (N.dst e)) edgeID portID aux ⟨N.dst e,rfl⟩ ⟨e,.inr rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [OAI.Computability.BorderVNP.Packing.CellAddressPhysical.srcKey N cell aux siteID edgeID portID F h, OAI.Computability.BorderVNP.Packing.CellAddressPhysical.dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,hs,rfl⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.dst e)) := ⟨⟨e,hs⟩,.inr rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [OAI.Computability.BorderVNP.Packing.CellAddressPhysical.destRow N cell siteID edgeID portID _ u hs] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open CellAddressCircuit CellAddressPhysical CellAddressViews

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

noncomputable def literals : Frame σ (σ ⊕ Bool) :=
  ((Frame.initial id).step fun b : Bool => .const b).withInput

/-- Reuse the true physical width and pointer fields, setting each virtual cell to its public site. -/
noncomputable def fields : Fields s m n s d d w (σ ⊕ Bool) where
  sites := F.sites
  cells := F.sites
  owner r j := .inr ((numberWords d).symm (F.sites r) j)
  ptr e j := .inl (F.ptr e j)
  edgeWidth e j := .inl (F.edgeWidth e j)
  auxWidth _ _ := .inr false
  portWidth p j := .inl (F.portWidth p j)

/-- Fixed circuit returning both wire ends, all ports and incoming totals in site-local coordinates. -/
noncomputable def frame : Frame σ (View s m n s × Fin w) :=
  (CellAddressViews.frame (fields F)).subst literals

/-- Two shared constant wires suffice in addition to the one-site-per-cell address pass. -/
theorem frame_size : (frame F).size ≤ 2 + gateBound s m n s d d w + labelBound s m n d d +
    Fintype.card (View s m n s)*w*(60*d+16) := by
  have hl := Frame.step_size_le (Frame.initial (id : σ → σ)) (fun b : Bool => .const b) 1 (fun _ => le_rfl)
  simp only [Frame.initial_size,Fintype.card_bool,zero_add,mul_one] at hl
  have hs := CellAddressViews.frame_size (fields F)
  simp only [frame,Frame.subst_size,literals,Frame.withInput_size]
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ v, incoming N v < 2^w)

theorem eval_literals (x : σ → Bool) (i : σ ⊕ Bool) :
    literals.eval x i = i.elim x id := by
  rcases i with a | b <;> simp [literals,StatementCircuit.Expr.eval]

include h in
omit [Fintype P] in
theorem represents :
    Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edge e
  · intro v; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.portHole i hi

include fit in
theorem capacity (c : Fin s) :
    guessedSize N siteID c + siteSize N siteID c (fun _ => 0) + suppliedSize N siteID c < 2^w := by
  simp only [siteSize,Finset.sum_const_zero,Nat.add_zero]
  by_cases hc : c ∈ Set.range siteID
  · rcases hc with ⟨v,rfl⟩
    rw [guessed_relabel,supplied_relabel]
    exact fit v
  · have hsite (v : N.Site) : siteID v ≠ c := fun h => hc ⟨v,h⟩
    let : IsEmpty (N.InsideEdge siteID c) := ⟨fun e => hsite _ e.property.1⟩
    let : IsEmpty (Supplied N siteID c) := ⟨fun u => by
      rcases u with e | p
      · exact e.property.elim (hsite _) (hsite _)
      · exact hsite _ p.property⟩
    simp [guessedSize,suppliedSize]

include h fit

/-- A source column reads the actual beginning of its incident word in the site's own slab. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
    wireStart N edgeID portID (N.src e) ⟨e,.inl rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

/-- A destination column uses the same slot as the source on a self-loop. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
    wireStart N edgeID portID (N.dst e) ⟨e,.inr rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedRowSetupPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open Cube Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM

/-- Convert the loaded endpoint count and grouping place into packet trial counts. -/
def packetRadices : Code := .block [.binary .mul 11 10 10,.binary .mul 12 12 12,
  .binary .mul 19 19 13,.binary .mul 19 19 2]

/-- Native packet setup. The static gadget parameters use the fixed literal table;
all layout-dependent operands are loaded from the primary frame and its two arrays. -/
def packet (n b h K s : ℕ) : Code := .seq single (.seq packetRadices (parameters n b h K s))

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPacketStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Cube.Physical.Owned Cube.Tally DiagonalResidueRAM VPVNP.BurstRAM Owned OwnedVertex

variable {w n b h K s : ℕ} (l : OwnedRowSetup.Layout)
variable (D : PacketRowData n l.d l.blocks b h K s)

/-- Fixed native packet scatter including its register initialization. -/
def packetStage (n b h K s : ℕ) : Code :=
  .seq (OwnedRowSetup.packet n b h K s) (rowLoop (packetCandidate n) (ownedPacket n b h K s))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedStrictScatter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Packet scatter followed by both ordered singleton passes. -/
def strictScatter (n b h K s : ℕ) : Code := .seq (packetStage n b h K s) (doubleStage n)

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Tally Constants

/-- Keep the outgoing vertex cursor and the two actual singleton radix powers
before converting those powers to the strict packet-loop dimensions. -/
def snapshot : Code := .block [.copy 61 7,.copy 6 11,.copy 7 12]

/-- Store one metadata field and advance the descriptor cursor. -/
def push (src : Reg) : Code := .block [.store 51 src,.binary .add 51 51 1]

/-- Append a fixed-template natural to the actual descriptor. -/
def pushLiteral (value : ℕ) : Code := .seq (literal (digits value)) (push 58)

/-- Derive the descriptor address from the sparse packet-trial allocation and
write the first two fields from the fixed selector parameters. -/
def beginHeader : Code := .block [.binary .mul 50 19 11,.binary .mul 50 50 16,.binary .add 50 17 50,
  .copy 51 50,push 8,push 9]

/-- Materialize the complete packet descriptor and the digit scratch pointer.
The raw row always occupies the first dimension words at H[0]. -/
def metadata (n h s : ℕ) : Code := .block [beginHeader,pushLiteral (Fintype.card (Edge (n+1))),
  CubeLengths.field 9 0,push 9,.binary .add 53 5 1,push 53,
  .constant 53 8,.binary .add 53 50 53,push 53,pushLiteral h,pushLiteral s,.copy 8 50]

/-- Read H[1] and derive its actual row-major address. Install the coordinate
count and the raw row for clearing before the selected-role subtotal traversal. -/
def rowAddress : Code := .block [CubeLengths.field 59 1,.binary .mul 53 14 10,.binary .add 53 53 15,
  .binary .add 57 5 1,.binary .mul 53 53 57,.binary .add 59 59 53,.copy 56 0,.copy 58 9]

/-- Read the scalar shape, retain its native radix powers and install packet parameters. -/
def prime (n b h K s : ℕ) : Code := .block [OwnedRowSetup.single,snapshot,OwnedRowSetup.packetRadices,
  OwnedRowSetup.parameters n b h K s]

/-- Install all shape, packet, scalar, metadata and row address registers. -/
def setup (n b h K s : ℕ) : Code := .seq (prime n b h K s) (.seq (metadata n h s) rowAddress)

/-- Prepare the direct guarded comparison and restore the caller's vertex cursor. -/
def finish : Code := .block [.copy 7 61,.copy 56 0,.binary .add 57 5 1,.copy 58 9,.copy 60 1]

/-- Strict row verifier for an already assembled incident packet bank. The two
singleton orientations are followed by restoring the ordered symbol registers. -/
def strictChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (DeclaredRow.strict n)
    (.seq SingleTally.swap (.seq finish compare))))

/-- Diagonal row verifier for one scalar orientation of an incident symbol. -/
def diagonalChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (SingleTally.oriented n) (.seq finish compare)))

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamCheckedRowClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA Physical

variable {n d : ℕ}

/-- The strict scatter and vertex passes each prepare the packet frame. Both
singleton orientations load their frame and perform the two three-tick swaps. -/
def strictSetupSlots (n b h K s : ℕ) :=
  2*(OwnedRowSetup.packet n b h K s).slots + 2*OwnedRowSetup.single.slots + 6

/-- Fixed allowance for scatter, directory and local tally setup plus the two final
guards of the clear and comparison loops and the strict tally's final register swap. -/
def roleFixed (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  strictSetupSlots n b h K s + tallySetup.slots + tallyFinish.slots + 5

/-- Four ticks to clear a coordinate, then the actual comparison body and its guard. -/
def coordinateTicks := 4+(CubeLengths.rowBody.slots+1)

/-- Coefficient in the team clock. Every quantity in it is fixed once the packet
format and tally setup instructions are fixed, independently of the label count and padding. -/
def formatCoefficient (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  TeamRowPrepare.setup.slots+1 + TeamRowPrepare.prepare.slots+5 +
    nativeProbe n K h (roleFixed n b h K s tallySetup tallyFinish) coordinateTicks +
    1000000*nativeBit n b h K s

/-- The actual packet and tally instruction tables determine a single constant. -/
def physicalCoefficient (n b h K s : ℕ) :=
  formatCoefficient n b h K s (LocalRow.setup n b h K s) LocalRow.finish

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingOutputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressViews ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Word length after the cable triples and before further geometry results. -/
def count (m C J A : ℕ) := m*2+C+C+J*2+A*2

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews GeometryFrameEncoding VPVNP.VerifierNetwork
open scoped Classical

variable {s m n C d k w J A o L R : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

theorem sort_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+y)*(30*x+8)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+40*y+63)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+L)*(30*L+8)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+40*L+63)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

theorem padded {x : ℕ} (h : x ≤ R) (pos : 0 < R) : 2^(Nat.clog 2 x) ≤ 2*R := by
  by_cases hx : x=0
  · subst x; simp; omega
  · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero hx)).le.trans (by omega)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

/-- One incident side of a strict symbol pair. Scatter the native packets and
both singleton orientations, then append the owned vertices to the directory. -/
def strictSide (n b h K s : ℕ) : Code :=
  .seq (strictScatter n b h K s) (.seq (OwnedRowSetup.packet n b h K s) (OwnedVertex.vertexRow n))

/-- An equal-symbol row has one ordered singleton pass. -/
def diagonalSide (n : ℕ) : Code := singleStage n

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeTeamOwnedGroups
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA

/-- A strict role scatters its half cube and both singleton orientations, appends
its owned vertex triples, then checks the freshly recomputed declaration row. -/
def strictRole (n b h K s : ℕ) : Code :=
  (OwnedStages.strictSide n b h K s).seq (LocalRow.strictChecked n b h K s)

/-- A repeated-symbol role handles its one singleton orientation and checks
its declared directional lengths. -/
def diagonalRole (n b h K s : ℕ) : Code :=
  (OwnedStages.diagonalSide n).seq (LocalRow.diagonalChecked n b h K s)

/-- Start appending three-word vertex records at the directory pointer in field 78. -/
def startVertices : Code := readFrame 7 62 63 78

/-- Convert the advanced word cursor into a vertex count and publish it in frame 46. -/
def finishVertices : Code := .block [readFrame 54 62 63 78,.binary .sub 55 7 54,
  .constant 56 3,.binary .div 55 55 56,writeFrame 55 62 63 46]

/-- Complete finite native group-stage bytecode used before emitting packet-call identifiers. -/
def ownedGroups (n b h K s : ℕ) : Code := .block [startVertices,
  scan (strictRole n b h K s) (diagonalRole n b h K s),finishVertices]

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedLiveCuts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open Crossing Shortening Shortening.SeedIntervals ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

theorem formula_size {σ : Type*} {D M k w : ℕ} (p : PublicPopulation.Pins (Fin M) σ k w)
    (z : (Fin M × Band D) × Input × Fin w) : (inputFormula p z).size ≤ 12 := by
  rcases z with ⟨⟨u,b⟩, f,j⟩
  cases f <;> cases b <;> simp [inputFormula,mux,StatementCircuit.Expr.size]

theorem zeroValue (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [value,ih]

/-- One computed layout of all old band starts, spans and matched ordinals. The same layout
works for every geometric network represented by the raw words and any previous history. -/
theorem live_cut_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ ((Fin M × Band D) × Result × Fin w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
          M*Fintype.card (Band D)*(48*w) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          (∀ c, value (x ∘ p.width (slot c)) = N.width c) →
          ∀ c b r, value (fun j => f.eval x ((slot c,b),r,j)) =
            r.read (liveDescriptor N slot bin perm m (fun a => (code a).val) c b) := by
  obtain ⟨C,e,sc⟩ := PoolCircuit.scatter_frames D m hm
  refine ⟨C,e,fun M k w A σ _ _ p code perm => ?_⟩
  obtain ⟨bounds,hb,eb⟩ := sc k w p code perm
  let joined := parallelFrame (Frame.initial (id : σ → σ)) (parallelFrame (PublicPopulation.offsets p) bounds)
  let inputs := joined.step (inputFormula (D := D) p)
  obtain ⟨f,hf,ef⟩ := exists_local_cutFrame w inputs
  refine ⟨f,?_,?_⟩
  · have hi := Frame.step_size_le joined (inputFormula (D := D) p) 12 (formula_size p)
    have hcard : Fintype.card Input = 4 := by decide
    simp only [Fintype.card_prod,Fintype.card_fin,hcard,joined,parallelFrame_size,Frame.initial_size,zero_add] at hi
    simp only [Fintype.card_prod,Fintype.card_fin] at hf hb
    change inputs.size ≤ _ at hi
    calc
      _ ≤ inputs.size + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) := hf
      _ ≤ ((PublicPopulation.offsets p).size + PoolCircuit.scatterCost (Fintype.card A) M D C e k w +
            ((M*Fintype.card (Band D))*(4*w))*12) + 1 + M*Fintype.card (Band D)*(3300*(w+1)^2) :=
        Nat.add_le_add_right (Nat.add_le_add_right (hi.trans (by omega)) _) _
      _ = _ := by ring
  · intro P bits N bin slot x hx fits widths c b r
    let L := Names.denseLayout N slot
    let dense := denseBin N slot bin
    let q := Names.denseSlot N slot c
    let d := liveDescriptor N slot bin perm m (fun a => (code a).val) c b
    have hc : L.width q = N.width c := Names.width_slot N _ _ c
    have hroom := live_fits N slot bin perm m w (fun a => (code a).val) fits c
      ((widths c).symm ▸ value_lt _) b
    apply ef x (slot c,b) d _ hroom.1 hroom.2.1 hroom.2.2 r
    intro field
    cases ha : bin c with
    | none =>
      have inactive : x (p.active (slot c)) = false := (hx.active c).trans (ha ▸ rfl)
      have hfr : d = frozenDescriptor L 0 q b := live_frozen N slot bin perm m _ c ha b
      rw [hfr]
      cases field <;> cases b <;>
        simp [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          inactive,Input.read,frozenDescriptor,zeroValue]
      all_goals exact (widths c).trans hc.symm
    | some a =>
      have active : x (p.active (slot c)) = true := (hx.active c).trans (ha ▸ rfl)
      have hdense : PublicPopulation.Represents p L dense (denseRows N slot) code x :=
        dense_represents N slot bin p code x hx
      have hd (a : A) : count L dense a < 2^w := (dense_count N slot bin a).trans_lt (fits a)
      have hlabel : dense q = some a := by simpa only [dense,q,denseBin,Function.comp_apply,Equiv.symm_apply_apply] using ha
      have hrow : denseRows N slot q = slot c := by simp [denseRows,q]
      have hget (t : Bool) := eb L dense (denseRows N slot) x hdense hd q a hlabel b t
      rw [hrow] at hget
      have hoff := PublicPopulation.offsets_dense p N bin slot code x hx fits c a ha
      have hfr := live_charged N slot bin perm m (fun a => (code a).val) c a ha b
      change value _ = field.read (liveDescriptor N slot bin perm m _ c b)
      rw [hfr]
      cases field <;>
        simp only [inputs,Frame.step_eval,joined,inputFormula,mux_eval,StatementCircuit.Expr.eval,
          parallelFrame_eval_inl,parallelFrame_eval_inr,Frame.initial_eval,id_eq,active,
          Bool.true_and,ite_true,Input.read,descriptor]
      · exact hoff
      · exact (widths c).trans hc.symm
      · exact hget false
      · exact hget true

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInstall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening.StaticRows VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

/-- Cell address pass output order: cable/argument ends, site prefixes, then
the three ends of the internal, auxiliary, and supplied regions of each cell. -/
abbrev Views := CellAddressViews.View

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) {S : Type*} [Fintype S]
variable {n p C : ℕ} (seed : S ↪ Fin n) (oldSites oldEdges : ℕ)

abbrev V := Views (siteCapacity e oldSites n) (edgeCapacity e oldEdges n) p C

noncomputable def endPin (s : S) (u : TemplateEdge e) (source : Bool) :
    V (p := p) (C := C) e oldSites oldEdges (n := n) :=
  let k := edgeSlot e oldEdges (seed s) u
  if source then .inl (.inl (.inl k)) else .inl (.inl (.inr k))

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (view : Frame σ (V (p := p) (C := C) e oldSites oldEdges (n := n) × Fin w))
variable (ids : Frame σ (Fin (siteCapacity e oldSites n) × Fin w))

/-- Numeric inputs of the bank circuit in terms of true site and cable address views. -/
noncomputable def rawWord (x : σ → Bool) (s : S) : Raw e → ℕ
  | .inl i => value (fun j => counts.eval x (s,i,j))
  | .inr ⟨v,none⟩ => value (fun j => view.eval x (.inr (.inl (siteSlot e oldSites (seed s) v)),j))
  | .inr ⟨v,some none⟩ => value (fun j => ids.eval x (siteSlot e oldSites (seed s) v,j))
  | .inr ⟨v,some (some r)⟩ =>
    match reference e v r with
    | none => 0
    | some (u,source) => value (fun j => view.eval x (endPin e seed oldSites oldEdges s u source,j))

noncomputable def zero : Frame σ Unit :=
  (Frame.initial (Empty.elim : Empty → σ)).step (fun _ => .const false)

theorem zero_size : (zero (σ := σ)).size ≤ 1 := by
  simpa [zero] using Frame.step_size_le (Frame.initial (Empty.elim : Empty → σ))
    (fun _ : Unit => .const false) 1 (fun _ => le_rfl)

theorem false_word {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

/-- Concrete Boolean pin selection from the public profile, cell-layout, and box-ID frames.
All operands are read from the exact static geometry rows. -/
noncomputable def install : Frame σ (S × Raw e × Fin w) :=
  let all := Crossing.parallelFrame counts (Crossing.parallelFrame view (Crossing.parallelFrame ids zero))
  all.select fun (i : S × Raw e × Fin w) => match i.2.1 with
    | .inl h => .inl (i.1,h,i.2.2)
    | .inr ⟨v,none⟩ => .inr (.inl (.inr (.inl (siteSlot e oldSites (seed i.1) v)),i.2.2))
    | .inr ⟨v,some none⟩ => .inr (.inr (.inl (siteSlot e oldSites (seed i.1) v,i.2.2)))
    | .inr ⟨v,some (some r)⟩ =>
      match reference e v r with
      | none => .inr (.inr (.inr ()))
      | some (u,source) => .inr (.inl (endPin e seed oldSites oldEdges i.1 u source,i.2.2))

/-- The three source programs occur once, and absent rectangular pins share one zero. -/
theorem install_size :
    (install e seed oldSites oldEdges counts view ids).size ≤ counts.size + view.size + ids.size + 1 := by
  simp only [install,Frame.select_size,Crossing.parallelFrame_size]
  have h := zero_size (σ := σ)
  omega

/-- Every actual input word of the complete packet compiler agrees with its assigned
physical source, merged directory ID, or guessed histogram. -/
theorem install_value (x : σ → Bool) (s : S) (r : Raw e) :
    value (fun j => (install e seed oldSites oldEdges counts view ids).eval x (s,r,j)) =
      rawWord e seed oldSites oldEdges counts view ids x s r := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · simp [install,rawWord]
  · simp [install,rawWord]
  · simp [install,rawWord]
  · cases hr : reference e v b with
    | none => simp [install,hr,rawWord,zero,false_word,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]
    | some u => rcases u with ⟨u,side⟩; simp [install,hr,rawWord]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalReportFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords DiagonalTallyCellReports
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Per-cell private count and every scalar used by a gadget report word. -/
abbrev Pin (C g digits : ℕ) := Fin C ⊕ (Fin C × Fin g × Fin digits)

/-- Fixed gadget and bit ordinals encoded into the report portion of the template. -/
def countPins {C g digits : ℕ} (c : Fin C) : List (List (Pin C g digits)) :=
  List.ofFn fun i : Fin g => List.ofFn fun j : Fin digits => .inr (c,i,j)

variable {s m n C g digits w : ℕ}

def marker (c : Fin C) (i : Fin 3) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .input (.inr (.inr (i,c)),j)

noncomputable def constant (v : ℕ) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .const ((ParseBatchCounts.numberWords w).symm ⟨v % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j)

noncomputable def emit (ij : Pin C g digits × Fin w) : Expr (View s m n C × Fin w) :=
  match ij.1 with
  | .inl c => marker c 1 ij.2
  | .inr (c,i,j) => addWord (marker c 2) (constant (i.val*digits+j.val)) ij.2

/-- A single Boolean step on the already shared owner/address outputs. -/
noncomputable def frame {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    Frame σ (Pin C g digits × Fin w) := base.step emit

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
  (portID : P ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
  {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

end Packing.FinalReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallySidecarDecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalResidueRAM DiagonalTallyBits

/-- The first field is the number of marked positions. The raw start, width, and
packed destination are passed by the bundle traversal in registers 16, 17 and 20. -/
def headerSetup : Code := .block [.copy 50 16,.constant 51 1,.copy 52 17,.copy 53 20,.constant 63 1]

/-- Compute the number of subsequent fields by reading the actual packed count. -/
def rowsSetup : Code := .block [.load 51 20,.constant 58 3,.binary .mul 51 51 58]

/-- Decode the count, then the indicated number of three-field rows. -/
def decode : Code := .block [headerSetup,pack,rowsSetup,pack]

end TallySidecar

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedProfileState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C249 := (output e p bin perm positive first q).layout

/-- Work allocation used by the virtual address pass for newly inserted profile sites. -/
noncomputable def workAt : (G_C249 e p bin perm positive first q).Site → ℕ
  | .inl _ => 0
  | .inr ⟨a,v⟩ => BankCharges.volume e (blocks p.layout bin perm m a) (q a).val v

variable (a : S) {ns ne np : ℕ} (siteID : (G_C249 e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G_C249 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- Numeric profile operands installed by the site's virtual singleton cell. -/
noncomputable def raw := physicalRaw e p bin perm positive first q a id
  (workAt e p bin perm positive first q) siteID edgeID portID (fun _ => 0)

/-- One native origin block, with the selected first spoke and the fixed histogram. -/
noncomputable def originSite : Site :=
  let v := seedSite e p bin perm positive first q a (.inl ())
  let tape := emitted e first (raw e p bin perm positive first q a siteID edgeID portID) (.inl ())
  ⟨workAt e p bin perm positive first q v,incoming (G_C249 e p bin perm positive first q) v,[],[tape]⟩

variable (binName : S → ℕ)

/-- Charged cables at the terminal, in the allocator's stable physical cable order. -/
noncomputable def eligible (d : Fin D) : List {z : p.layout.Edge // bin z = some (perm d a)} :=
  let key := fun z : {z : p.layout.Edge // bin z = some (perm d a)} => Fintype.equivFin p.layout.Edge z.val
  letI := LinearOrder.lift' key ((Fintype.equivFin _).injective.comp Subtype.val_injective)
  Finset.univ.sort

/-- For this orientation there is exactly one hook of each old matched cable at the terminal. -/
noncomputable def hookRows (t : Fin D × Bool) : List Record :=
  (eligible p bin perm a t.1).map fun z =>
    terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
      siteID edgeID portID binName t.1 z (decide (positive z.val = t.2))

/-- One native terminal block: selector, feeder and padding checks, followed by its
actual clipped hook rows in public old-cable order. -/
noncomputable def terminalSite (t : Fin D × Bool) : Site :=
  let v := seedSite e p bin perm positive first q a (.inr (.inl t))
  let tape := emitted e first (raw e p bin perm positive first q a siteID edgeID portID) (.inr (.inl t))
  ⟨workAt e p bin perm positive first q v,incoming (G_C249 e p bin perm positive first q) v,[],
    [tape ++ hookRows e p bin perm positive first q a siteID edgeID portID binName t]⟩

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedPaidModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Crossing.CellBox Shortening Shortening.CombiningStep PaidBox
open scoped Classical

namespace PaidSite

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 (prettyPrint := false) "G₀" => (output e p bin perm positive first q).layout
local notation3 (prettyPrint := false) "here₀" => PaidPhysical.site e p bin perm positive first q s a v
local notation3 (prettyPrint := false) "ws" => PaidBox.widths (e.net a) v
local notation3 (prettyPrint := false) "cp₀" => Subtype.val (q s) a
local notation3 (prettyPrint := false) "inc₀" => incoming G₀ here₀

/-- Intrinsic incoming base of each physical term cable or feeder, in stable public edge order. -/
noncomputable def starts (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  wireStart G₀ edgeID portID here₀
    (PaidPhysical.cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))

local notation3 (prettyPrint := false) "start₀" => starts e p bin perm positive first q s a v edgeID portID


variable (position : e.Entry → ℕ)

/-- The persistent intrinsic birth program of an actual newly inserted paid site. -/
noncomputable def physical : Site := born ws cp₀ inc₀ start₀ (tableFactor e position a v)



variable (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)





variable (values : ℕ → K) (hvals : ∀ i, values (position i) = e.entry i)

end PaidSite
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankRoundSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedBank InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

noncomputable abbrev L_C265 := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L_C265 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C265 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- The actual persistent programs at all sites of the chosen physical output.
Retained interval lists may be supplied in the stable public sort order. -/
noncomputable def roundSites : (L_C265 e p bin perm positive first q).Site → Site
  | .inl v => (old v).retain (incoming (L_C265 e p bin perm positive first q) (.inl v)) (cuts v)
  | .inr ⟨a,.inl _⟩ => originSite e p bin perm positive first q a siteID edgeID portID
  | .inr ⟨a,.inr (.inl t)⟩ => terminalSite e p bin perm positive first q a siteID edgeID portID binName t
  | .inr ⟨a,.inr (.inr ⟨i,v⟩)⟩ => PaidSite.physical e p bin perm positive first q a i v edgeID portID position

noncomputable abbrev installed := roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts

/-- Each stored program's current input area has the exact physical size of
its incident cable and external port words. -/
theorem roundSites_incoming (v : (L_C265 e p bin perm positive first q).Site) :
    (installed e p bin perm positive first q binName position siteID edgeID portID old cuts v).incoming =
      incoming (L_C265 e p bin perm positive first q) v := by
  rcases v with v | ⟨a,(_ | _ | ⟨i,v⟩)⟩ <;> rfl

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedBatchEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM

/-- Fetch the three physical frame operands before any task-array access. -/
def loadDirectory : Code := .block [
  readFrame 40 62 63 30, readFrame 41 62 63 89, readFrame 42 62 63 90]

/-- The native argument-preparation stage on the common evaluator ABI. -/
def entry : Code := .seq loadDirectory scan

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedTaskBuilder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Public bases for one execution of the cell-task producer. -/
structure Layout where
  /-- Start of the extended shared frame. -/
  frame : ℕ
  /-- Identity of the executing team. -/
  team : ℕ
  /-- Number of public cell rows. -/
  cells : ℕ
  /-- Number of public cable slots preceding the supplied-width section. -/
  cables : ℕ
  /-- Start of the global three-word owner/call directory. -/
  calls : ℕ
  /-- Start of the two-word owner and supplied-bank rows. -/
  banks : ℕ
  /-- Start of the combined endpoint-offset and supplied-width output. -/
  offsets : ℕ
  /-- Start of this team's compact seven-word initializer task directory. -/
  tasks : ℕ
  /-- Pointer in frame word 92 to the eight fixed allocation parameters. -/
  control : ℕ
  /-- Start of the sorted descriptor word output. -/
  sorted : ℕ
  /-- Padded number of descriptor words, preceding their inverse row ordinals. -/
  padded : ℕ
  /-- Raw ordinal of the first stop marker, after cell starts and all chunk words. -/
  stops : ℕ
  /-- Temporary bit arena for the packet builder. -/
  scratch : ℕ
  /-- Arena of compact bursts retained until the dispatch pass. -/
  bursts : ℕ
  /-- Reserved address span between two scratch starts. -/
  scratchStride : ℕ
  /-- Reserved address span between two burst starts. -/
  burstStride : ℕ
  /-- Array of actual compact report/use tail lengths produced for these cells. -/
  tails : ℕ

/-- Fixed small indirect header loads, using register 61 as the control pointer. -/
def controlWord (r : Reg) (f : Word 8) : Code :=
  .block [.constant 63 f, .binary .add 62 61 63, .load r 62]

/-- Fetch the immutable shared frame and header, and initialize both row cursors. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 0,readFrame 5 62 63 15,readFrame 6 62 63 14,
  readFrame 7 62 63 72,readFrame 8 62 63 87,readFrame 60 62 63 7,
  .binary .mul 60 2 60,.binary .add 8 8 60,
  readFrame 61 62 63 92,controlWord 9 0,controlWord 10 1,.binary .add 10 9 10,
  controlWord 11 2,controlWord 12 3,controlWord 13 4,controlWord 14 5,controlWord 15 6,
  readFrame 16 62 63 89,.publicWord 17 0,.constant 63 90,.binary .add 17 17 63,
  .copy 18 0,.copy 19 0,controlWord 0 7]

/-- Resolve all word fields from the original sparse placement and sorted output.
Only an owned cell combines its supplied width and report tail. The owner is register 21, the task write pointer is 20, and the task words are 24 through 30. -/
def gather : Code := .block [
  .constant 20 7,.binary .mul 20 20 19,.binary .add 20 16 20,
  .binary .mul 31 2 18,.binary .add 31 7 31,.load 21 31,.binary .add 31 31 1,.load 26 31,
  .binary .add 31 10 18,.load 24 31,.binary .add 24 9 24,.binary .add 24 24 1,
  .binary .add 31 11 18,.binary .add 31 10 31,.load 25 31,.binary .add 25 9 25,
  .binary .add 31 8 18,.load 27 31,.binary .add 31 0 18,.load 32 31,
  .ifEq 21 4 (.binary .add 27 27 32) .nop,
  .binary .mul 28 14 18,.binary .add 28 12 28,.binary .mul 29 15 18,.binary .add 29 13 29,
  .binary .mul 30 3 18,.binary .add 30 6 30]

/-- Write a populated seven-word row, then advance the owned-row cursor. -/
def emit : Code := .seq (pushWords [24,25,26,27,28,29,30]) (.binary .add 19 19 1)

/-- Store the selected words and advance the global cell counter. -/
def commitRow : Code := .seq (.store 30 21) (.seq (.ifEq 21 4 emit .nop) (.binary .add 18 18 1))

/-- Publish the global owner and emit the local task exactly for its designated team. -/
def body : Code := .seq gather commitRow

/-- The owner-filtered task producer, including publication of frame word 90. -/
def program : Code := .seq setup (.seq (.whileLt 18 5 body) (.store 17 19))

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketSupplementalBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM

/-- Read the exclusive descriptor endpoint from the seven-word task table and the
four control scalars from the local owned-cell table. -/
def readRow : Code := .block [
  .constant 44 7,.binary .mul 45 44 43,.binary .add 45 41 45,.constant 44 1,.binary .add 45 45 44,
  .load 46 45,.constant 47 12,.binary .sub 2 46 47,
  .constant 47 4,.binary .mul 45 47 43,.binary .add 45 42 45,
  .load 3 45,.binary .add 45 45 44,.load 4 45,.binary .add 45 45 44,.load 5 45,
  .binary .add 45 45 44,.load 6 45]

/-- Read, patch, then advance to the next owned row. -/
def body : Code := .seq readRow (.seq Supplement.code (.binary .add 43 43 44))

/-- The loop executes precisely once per owned cell, including teams with zero cells. -/
def scan : Code := .seq (.constant 43 0) (.whileLt 43 40 body)

/-- Initialize the count and two pointers from the genuine current geometry frame.
Control word 11 is read indirectly through the directory pointer in slot 92. -/
def loadDirectory : Code := .block [readFrame 40 62 63 90,readFrame 41 62 63 89,
  readFrame 42 62 63 92,.constant 63 11,.binary .add 62 42 63,.load 42 62]

/-- Public evaluator entry for the sparse supplemental prepass. -/
def entry : Code := .seq loadDirectory scan

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {tasks controls count i : ℕ}

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

/-- Six numeric operands needed by an inherited equality command. -/
inductive Arg where | work | extent | oldBase | clip | newBase | width
  deriving DecidableEq

instance : Fintype Arg := ⟨{.work,.extent,.oldBase,.clip,.newBase,.width},by intro x; cases x <;> simp⟩

/-- A public row carries its enable bit, the owning site pointer, and six scalar operands. -/
abbrev Column (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Arg × Fin w))

variable {D m old np seeds d w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Pointers to the actual preceding and successor sparse circuit fields. -/
structure Fields (σ : Type*) where
  /-- Presence of an old cable row, including live cables of width zero. -/
  occupied : Fin old → σ
  /-- Static occupancy of the exterior argument directory. -/
  portUsed : Fin np → Bool
  /-- Presence of each sewn successor row. -/
  successor : Fin (edgeCapacity e old seeds) → σ
  /-- Old source, destination and attachment names. -/
  pointer : End old np → Fin d → σ
  /-- Old canonical incidence starts, from the singleton-cell view pass. -/
  oldView : End old np → Fin w → σ
  /-- New canonical incidence starts, from the successor view pass. -/
  newView : End (edgeCapacity e old seeds) np → Fin w → σ
  /-- Actual clipped old starts and spans from the band cutting circuit. -/
  cut : Fin old × Band D → CutCircuit.Result → Fin w → σ
  /-- Current exterior word widths, unchanged by the cut pass. -/
  portWidth : Fin np → Fin w → σ
  /-- Lookup of the owning site's old private work prefix. -/
  work : End old np → Fin w → σ
  /-- Lookup of the owning site's full old extent (work plus old incoming). -/
  extent : End old np → Fin w → σ

/-- Select source or destination of an old endpoint row. -/
def edgeEnd {M n : ℕ} (r : Fin M) (side : Bool) : End M n :=
  .inl (if side then .inl r else .inr r)

/-- The endpoint supplying a public row's pointer and old local address. -/
def endpoint : Row old D np → End old np
  | .inl ((r,_),side) => edgeEnd r side
  | .inr p => .inr p

variable {σ : Type*} [Fintype σ] (F : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e σ)

def chosen (r : Fin old) (b : Band D) : Expr σ :=
  .input (F.successor (bandCandidate e seeds 0 r b))

def distinctEnds (r : Fin old) : Expr σ :=
  .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (fun j => .input (F.pointer (.inl (.inl r)) j)) (fun j => .input (F.pointer (.inl (.inr r)) j)))

def enabled : Row old D np → Expr σ
  | .inr p => .const (F.portUsed p)
  | .inl ((r,_),true) => .input (F.occupied r)
  | .inl ((r,_),false) => .and (.input (F.occupied r)) (distinctEnds e F r)

def next (r : Fin old) (b : Band D) (side : Bool) (j : Fin w) : Expr σ :=
  mux (chosen e F r b) (.input (F.newView (edgeEnd (bandCandidate e seeds (if side then 0 else 1) r b) true) j))
    (.input (F.newView (edgeEnd (bandCandidate e seeds 2 r b) side) j))

def operand (row : Row old D np) (j : Fin w) : Arg → Expr σ
  | .work => .input (F.work (endpoint row) j)
  | .extent => .input (F.extent (endpoint row) j)
  | .oldBase => .input (F.oldView (endpoint row) j)
  | .clip => row.elim (fun u => .input (F.cut u.1 .start j)) (fun _ => .const false)
  | .newBase => row.elim (fun u => next e F u.1.1 u.1.2 u.2 j) (fun p => .input (F.newView (.inr p) j))
  | .width => row.elim (fun u => .input (F.cut u.1 .span j)) (fun p => .input (F.portWidth p j))

def expression : Row old D np × Column d w → Expr σ
  | (r,.inl ()) => enabled e F r
  | (r,.inr (.inl j)) => .input (F.pointer (endpoint r) j)
  | (r,.inr (.inr (a,j))) => operand e F r j a

/-- A single fixed sparse pass supplying the fields of every possible old endpoint/port tie. -/
noncomputable def source : Frame σ (Row old D np × Column d w) := (Frame.initial id).step (expression e F)

/-- Gate bound of the source/retained mux pass, allowing arbitrary endpoint and width word sizes. -/
theorem source_size : (source e F).size ≤ Fintype.card (Row old D np) * (1+d+6*w)*(30*d+16) := by
  have he (r : Fin old) : (distinctEnds e F r).size ≤ 30*d+4 := by
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_size (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j)))
      (fun j => (StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j))) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [distinctEnds,StatementCircuit.Expr.size]
    omega
  have bound (i : Row old D np × Column d w) : (expression e F i).size ≤ 30*d+16 := by
    rcases i with ⟨row,col⟩
    rcases row with ⟨⟨r,b⟩,side⟩ | p
    all_goals rcases col with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals first | cases side <;> cases a | cases side | cases a | skip
    all_goals simp only [expression,enabled,operand,Sum.elim_inl,Sum.elim_inr,next,
      mux,chosen,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he r; omega)
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expression e F) (30*d+16) bound
  have hA : Fintype.card Arg = 6 := by decide
  simpa [source,Fintype.card_prod,Fintype.card_sum,hA,Nat.add_assoc] using h

/-- The source flag reads old row presence and suppresses precisely the duplicated destination of a loop. -/
theorem source_live (x : σ → Bool) (r : Fin old) (b : Band D) (side : Bool) :
    (source e F).eval x (.inl ((r,b),side),.inl ()) = true ↔ x (F.occupied r) = true ∧
    (side = true ∨ value (x ∘ F.pointer (.inl (.inl r))) ≠ value (x ∘ F.pointer (.inl (.inr r)))) := by
  cases side
  · simp only [source,Frame.step_eval,expression,enabled,distinctEnds,StatementCircuit.Expr.eval,
      Bool.and_eq_true,Bool.not_eq_true',Bool.false_eq_true,false_or]
    have h := OAI.Computability.BorderVNP.ParseRecords.eqWord_eval (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inl r)) j))
      (fun j => StatementCircuit.Expr.input (F.pointer (.inl (.inr r)) j)) ((Frame.initial id).eval x)
    simp only [wordValue,StatementCircuit.Expr.eval,Frame.initial_eval,id_eq] at *
    rw [Bool.eq_false_iff]
    exact and_congr_right' (not_congr h)
  · simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- Exterior row presence comes directly from the fixed argument layout. -/
theorem source_port_live (x : σ → Bool) (p : Fin np) :
    (source e F).eval x (.inr p,.inl ()) = F.portUsed p := by
  simp [source,expression,enabled,StatementCircuit.Expr.eval]

/-- The stored owner is the actual pointer of this endpoint or argument. -/
theorem source_owner (x : σ → Bool) (r : Row old D np) (j : Fin d) :
    (source e F).eval x (r,.inr (.inl j)) = x (F.pointer (endpoint r) j) := by
  simp [source,expression,StatementCircuit.Expr.eval]

/-- Values selected from the previously computed old and new physical directory columns. -/
def argValue (x : σ → Bool) (row : Row old D np) : Arg → ℕ
  | .work => value (x ∘ F.work (endpoint row))
  | .extent => value (x ∘ F.extent (endpoint row))
  | .oldBase => value (x ∘ F.oldView (endpoint row))
  | .clip => row.elim (fun u => value (x ∘ F.cut u.1 .start)) (fun _ => 0)
  | .newBase => row.elim (fun u =>
      if x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) then
        value (x ∘ F.newView (edgeEnd (bandCandidate e seeds (if u.2 then 0 else 1) u.1.1 u.1.2) true))
      else value (x ∘ F.newView (edgeEnd (bandCandidate e seeds 2 u.1.1 u.1.2) u.2)))
    (fun p => value (x ∘ F.newView (.inr p)))
  | .width => row.elim (fun u => value (x ∘ F.cut u.1 .span)) (fun p => value (x ∘ F.portWidth p))

/-- Each returned field has its prescribed scalar value on every actual assignment. -/
theorem source_value (x : σ → Bool) (row : Row old D np) (a : Arg) :
    value (fun j => (source e F).eval x (row,.inr (.inr (a,j)))) = argValue e F x row a := by
  cases row with
  | inl u =>
    cases hx : x (F.successor (bandCandidate e seeds 0 u.1.1 u.1.2)) <;> cases a <;>
      simp [source,expression,operand,argValue,chosen,next,mux_eval,StatementCircuit.Expr.eval,hx,Function.comp_def]
  | inr p => cases a <;>
      simp [source,expression,operand,argValue,StatementCircuit.Expr.eval,Function.comp_def,OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedEndpointViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews
open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The physical endpoint pins, including zero-width holes. All site staging and
placement columns are ignored by this virtual scan. -/
structure EndpointData (x : σ → Bool) : Prop where
  /-- The named source of a present cable. -/
  src : ∀ z, value (x ∘ F.ptr (.inl (.inl (edgeID z)))) = (F.sites (siteID (N.src z))).val
  /-- The named destination of a present cable. -/
  dst : ∀ z, value (x ∘ F.ptr (.inl (.inr (edgeID z)))) = (F.sites (siteID (N.dst z))).val
  /-- The site to which an exterior port is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- Cable word width. -/
  edge : ∀ z, value (x ∘ F.edgeWidth (edgeID z)) = N.width z
  /-- Exterior argument width. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Unoccupied old cable slots contribute no lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Unoccupied exterior port slots contribute no lanes. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

variable {x : σ → Bool} (h : EndpointData N F siteID edgeID portID x)

include h in
theorem virtual_rep : Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (OAI.Computability.BorderVNP.Packing.Inherited.Views.literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inl] using h.edge e
  · intro _; simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inr,id_eq] using OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · intro p; simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inr,id_eq] using OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,OAI.Computability.BorderVNP.Packing.Inherited.Views.eval_literals,Sum.elim_inl] using h.portHole i hi

variable [Fintype P] (fit : ∀ v, incoming N v < 2^w)
include h fit

/-- Read the exact beginning of any incident word, selecting the source for a loop. -/
theorem incident_value (v : N.Site) (z : Incident N v) :
    value (fun j => (Views.frame F).eval x (.inl (Layer.edgeEnd (edgeID z.val) (decide (N.src z.val = v))),j)) =
    wireStart N edgeID portID v z := by
  obtain ⟨z,hz⟩ := z
  have hv := virtual_rep N F siteID edgeID portID h
  by_cases hs : N.src z = v
  · subst v
    simp only [decide_true,Layer.edgeEnd,ite_true,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (OAI.Computability.BorderVNP.Packing.Inherited.Views.capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)
  · have hd := hz.resolve_left hs
    subst v
    simp only [hs,decide_false,Layer.edgeEnd,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (OAI.Computability.BorderVNP.Packing.Inherited.Views.capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)

/-- Every exterior port can be read directly from the endpoint directory. -/
theorem attached_value (v : N.Site) (p : Attached N v) :
    value (fun j => (Views.frame F).eval x (.inl (.inr (portID p.val)),j)) = portStart N edgeID portID v p := by
  obtain ⟨p,rfl⟩ := p
  simp only [Views.frame,Frame.subst_eval]
  exact (CellAddressViews.port_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (OAI.Computability.BorderVNP.Packing.Inherited.Views.capacity N siteID fit) p).trans (port_relabel N siteID edgeID portID _ _)

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open CellSparse ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

/-- Static relocation tags of an inherited record in the physical packet ABI. -/
def kind : Fin 9 → Kind := ![.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

def add (a b : WidthExpr Arg) := WidthExpr.binary .add a b

/-- Scalar expression of each field of the compact one-copy interval command. -/
def field : Fin 9 → WidthExpr Arg :=
  ![.const 1,.const 1,.field .width,add (.field .work) (add (.field .oldBase) (.field .clip)),
    .const 0,.const 1,add (.field .extent) (.field .newBase),.const 0,.const 1]

/-- A local absolute-address tie read from the actual public operands. -/
def command (x : Arg → ℕ) : Record :=
  .equal 1 (x .width) ⟨x .work+(x .oldBase+x .clip),0,1⟩ ⟨x .extent+x .newBase,0,1⟩

/-- The nine emitted fields and their tags are exactly the annotated canonical record. -/
theorem fields_command (x : Arg → ℕ) :
    List.ofFn (fun i => (kind i,(field i).eval x)) = marked (command x) := rfl

theorem field_nodes (i : Fin 9) : (field i).nodes ≤ 5 := by fin_cases i <;> decide

/-- A single local arithmetic pass adds the old and successor starts to their actual
staging prefixes. It preserves the computed owner and enable bit. -/
theorem emit {R σ : Type*} [Fintype R] [Fintype σ] (d w : ℕ)
    (src : Frame σ (R × Column d w)) :
    ∃ f : Frame σ (R × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))),
      f.size ≤ src.size + 1 + Fintype.card R * (4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = src.eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = src.eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) (r : R),
        let vals := fun a => value (fun j => src.eval x (r,.inr (.inr (a,j))))
        1 < 2^w → vals .work + (vals .oldBase + vals .clip) < 2^w →
        vals .extent + vals .newBase < 2^w →
        List.ofFn (fun i => (kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) = marked (command vals) := by
  let leaf (q : R × Fin 9) : Frame (R × Column d w) (Fin w) :=
    ((field q.2).frame w).subst (Frame.initial fun i : Arg × Fin w => (q.1,.inr (.inr i)))
  obtain ⟨joint,hsize,eval⟩ := Crossing.exists_parallelFrames leaf
  let names (q : R × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))) :
      (R × Column d w) ⊕ (Σ _ : R × Fin 9, Fin w) :=
    match q.2 with
    | .inl () => .inl (q.1,.inl ())
    | .inr (.inl j) => .inl (q.1,.inr (.inl j))
    | .inr (.inr (i,j)) => .inr ⟨(q.1,i),j⟩
  let result := (joint.withInput.select names).subst src
  refine ⟨result,?_,?_,?_,?_⟩
  · have bound (q : R × Fin 9) : (leaf q).size ≤ 500*(w+1)^2 := by
      have h := ((field q.2).frame_size w).trans (Nat.mul_le_mul_right _ (field_nodes q.2))
      simpa [leaf,← Nat.mul_assoc] using h
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun q _ => bound q)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at hs
    simp only [result,Frame.subst_size,Frame.select_size,Frame.withInput_size]
    calc
      _ ≤ src.size + (1 + Fintype.card R*9*(500*(w+1)^2)) := Nat.add_le_add_left
        (hsize.trans (Nat.add_le_add_left hs 1)) _
      _ = _ := by ring
  · intro x r; simp [result,names]
  · intro x r j; simp [result,names]
  · intro x r vals one oldRoom newRoom
    have wordRoom (a : Arg) : vals a < 2^w := value_lt _
    have mid : vals .oldBase + vals .clip < 2^w := by omega
    have fit (i : Fin 9) : (field i).Fits w vals := by
      fin_cases i <;> first
        | exact one
        | exact Nat.two_pow_pos _
        | exact wordRoom _
        | exact ⟨wordRoom .work,⟨wordRoom .oldBase,wordRoom .clip,mid⟩,oldRoom⟩
        | exact ⟨wordRoom _,wordRoom _,newRoom⟩
    have hword (i : Fin 9) : value (fun j => result.eval x (r,.inr (.inr (i,j)))) = (field i).eval vals := by
      let z := fun u : Arg × Fin w => src.eval x (r,.inr (.inr u))
      have hfun : (fun j => result.eval x (r,.inr (.inr (i,j)))) = ((field i).frame w).eval z := by
        funext j
        simp only [result,Frame.subst_eval,Frame.select_eval,names,Frame.withInput_eval_inr,eval,leaf]
        congr 1
        funext u
        simp [z]
      rw [hfun]
      exact (field i).frame_value w z (fit i)
    simpa only [hword] using fields_command vals

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit
open ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]

/-- All previously computed incidence and extent columns shared in this sparse pass. -/
abbrev Table (σ : Type*) (s old np seeds w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s old np s × Fin w) ⊕
    ((CellAddressViews.View (siteCapacity e s seeds) (edgeCapacity e old seeds) np (siteCapacity e s seeds) × Fin w) ⊕
     (((Fin old × Band D) × CutCircuit.Result × Fin w) ⊕ ((End old np × Fin w) ⊕ (End old np × Fin w)))))

variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)

/-- One batched lookup for all cable ends and ports, using the stable old site-name table. -/
noncomputable def prefixFrame (field : Fin s → Fin w → σ) : Frame σ (End old np × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (End old np)) oldF.sites (fun v j => .input (field v j))
    (fun u j => .input (oldF.ptr u j))

/-- Exact extent or private width of the site named by a real endpoint. -/
theorem prefix_value (field : Fin s → Fin w → σ) (x : σ → Bool) (v : Fin s) (u : End old np)
    (h : value (x ∘ oldF.ptr u) = (oldF.sites v).val) :
    value (fun j => (prefixFrame oldF field).eval x (u,j)) = value (x ∘ field v) :=
  PackedLookup.lookup_value _ _ _ _ x u v h

/-- Preserve the upstream raw pins, and compute the singleton-cell starts and both site prefixes. -/
noncomputable def table : Frame σ (Table e σ s old np seeds w) :=
  (parallelFrame (Views.frame oldF) (parallelFrame (Views.frame newF)
    (parallelFrame cut (parallelFrame (prefixFrame oldF work) (prefixFrame oldF extent))))).withInput

variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)

/-- Concrete wire names in the joined old/new address and clipped-interval table. -/
def tableFields : Fields (old := old) (np := np) (seeds := seeds) (d := d) (w := w) e (Table e σ s old np seeds w) where
  occupied i := .inl (occupied i)
  portUsed := portUsed
  successor i := .inl (successor i)
  pointer u j := .inl (oldF.ptr u j)
  oldView u j := .inr (.inl (.inl u,j))
  newView u j := .inr (.inr (.inl (.inl u,j)))
  cut r a j := .inr (.inr (.inr (.inl (r,a,j))))
  portWidth p j := .inl (oldF.portWidth p j)
  work u j := .inr (.inr (.inr (.inr (.inl (u,j)))))
  extent u j := .inr (.inr (.inr (.inr (.inr (u,j)))))

/-- Executable inherited operand frame assembled on the same branch's old and sewn directories. -/
noncomputable def inputs : Frame σ (Row old D np × Column d w) :=
  (source e (tableFields e oldF occupied portUsed successor)).subst (table e oldF newF cut work extent)

/-- The public two-epoch reader charges every shared lookup and scan once. -/
theorem inputs_size : (inputs e oldF newF cut work extent occupied portUsed successor).size ≤
    (table e oldF newF cut work extent).size + Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) := by
  simpa only [inputs,Frame.subst_size] using Nat.add_le_add_left
    (source_size e (tableFields e oldF occupied portUsed successor)) (table e oldF newF cut work extent).size

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerEndpoints
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D m old np seeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (oldID : p.layout.Edge ↪ Fin old) (seed : A ↪ Fin seeds)
local notation3 (prettyPrint := false) "G" => (output e p bin perm positive first q).layout
local notation3 (prettyPrint := false) "nextID" => outputRows e p bin perm positive first q oldID seed

/-- Occupancy of the source hook candidate distinguishes selected and retained old bands. -/
theorem candidate_zero (z : p.layout.Edge) (b : Band D) :
    bandCandidate e seeds 0 (oldID z) b ∈ Set.range nextID ↔
      (z,b) ∈ (partition p.layout bin perm m).selected := by
  change bandCandidate e seeds 0 (oldID z) b ∈ Set.range (edgeRows e p bin perm oldID seed) ↔ _
  rw [bandCandidate_mem_iff e p bin perm oldID seed]
  constructor
  · rintro ⟨u,hu,ht⟩
    obtain rfl := oldID.injective hu
    exact ht.mpr (by decide)
  · intro h
    exact ⟨z,rfl,iff_of_true h (by decide)⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The dynamic hook mux selects the canonical endpoint of the actual sewn cable,
also at source-first self-loops and retained destination ends. -/
theorem chosen_end (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    let side := decide (p.layout.src z.val = v)
    let new := oldBandWire e p bin perm positive first q v z b
    (if (z.val,b) ∈ (partition p.layout bin perm m).selected then
      edgeEnd (n := np) (bandCandidate e seeds (if side then 0 else 1) (oldID z.val) b) true
    else edgeEnd (bandCandidate e seeds 2 (oldID z.val) b) side) =
      edgeEnd (nextID new.val) (decide ((G).src new.val = .inl v)) := by
  intro side new
  by_cases h : (z.val,b) ∈ (partition p.layout bin perm m).selected
  · let c : ↥((partition p.layout bin perm m).selected) := ⟨(z.val,b),h⟩
    by_cases hs : p.layout.src z.val = v
    · have hz : new.val = .inl (.inl c) := by simp only [new,oldBandWire,OAI.Computability.BorderVNP.Packing.Inherited.cut,h,hs,dite_true]; rfl
      have ends : (G).src new.val = .inl v := by rw [hz]; exact congrArg Sum.inl hs
      rw [ite_eq_left h,decide_eq_true ends,hz]
      rw [show side = true from decide_eq_true hs]
      change edgeEnd (n := np) (bandCandidate e seeds 0 (oldID c.val.1) c.val.2) true =
        edgeEnd ((edgeRows e p bin perm oldID seed) (.inl (.inl c))) true
      exact congrArg (fun n => edgeEnd (n := np) n true)
        (hook_candidate e p bin perm oldID seed c).1.symm
    · have hz : new.val = .inl (.inr c) := by simp only [new,oldBandWire,OAI.Computability.BorderVNP.Packing.Inherited.cut,h,hs,dite_true,dite_false]; rfl
      have ends : (G).src new.val = .inl v := by rw [hz]; exact congrArg Sum.inl (z.property.resolve_left hs)
      rw [ite_eq_left h,decide_eq_true ends,hz]
      rw [show side = false from decide_eq_false hs]
      change edgeEnd (n := np) (bandCandidate e seeds 1 (oldID c.val.1) c.val.2) true =
        edgeEnd ((edgeRows e p bin perm oldID seed) (.inl (.inr c))) true
      exact congrArg (fun n => edgeEnd (n := np) n true)
        (hook_candidate e p bin perm oldID seed c).2.symm
  · let c : {u : (SeedIntervals.layout p.layout bin perm m).Edge // u ∉ (partition p.layout bin perm m).selected} :=
      ⟨(z.val,b),h⟩
    have hz : new.val = .inr (.inl c) := by simp only [new,oldBandWire,OAI.Computability.BorderVNP.Packing.Inherited.cut,h,dite_false]; rfl
    have ends : (G).src new.val = .inl (p.layout.src z.val) := by rw [hz]; rfl
    have sideEq : decide ((G).src new.val = .inl v) = side := by
      rw [ends]
      simp [side]
      exact ⟨Sum.inl.inj,congrArg Sum.inl⟩
    rw [ite_eq_right h,sideEq,hz]
    change edgeEnd (n := np) (bandCandidate e seeds 2 (oldID c.val.1) c.val.2) side =
      edgeEnd ((edgeRows e p bin perm oldID seed) (.inr (.inl c))) side
    exact congrArg (fun n => edgeEnd (n := np) n side) (retained_candidate e p bin perm oldID seed c).symm

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedScalarBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- Both absolute starts and the width fit the new site extent, including an empty interval. -/
theorem Slice.bases_le (p : Slice) (s : Site) {n : ℕ}
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n) :
    s.work+p.oldStart ≤ s.size+n ∧ s.size+p.newStart ≤ s.size+n ∧ p.width ≤ s.size+n := by
  unfold Site.size
  omega

namespace Layer

open Crossing Shortening Shortening.CombiningStep InheritedBank

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (v : p.layout.Site) {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
  (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

local notation3 (prettyPrint := false) "outN" => (output e p bin perm positive first q).layout
local notation3 (prettyPrint := false) "cutRow" => layerSlice e p bin perm binName positive first q v oldID nextID portID
local notation3 (prettyPrint := false) "inc" => incoming outN (.inl v)

/-- Each selected physical row satisfies the two addition guards required by the
fixed-width emitter, even if the row has zero lanes and starts at the bank end. -/
theorem slice_emit_room (r : LayerRow p v) (s : Site) (hin : s.incoming = incoming p.layout v)
    {w : ℕ} (hroom : max 1 (s.size+inc) < 2^w) :
    1 < 2^w ∧ s.work+(cutRow r).oldStart < 2^w ∧ s.size+(cutRow r).newStart < 2^w := by
  have cover := layer_covers e p bin perm binName positive first q v oldID nextID portID
  have member := (mem_layerCuts e p bin perm binName positive first q v oldID nextID portID).mpr ⟨r,rfl⟩
  have bound := (cutRow r).bases_le s ((cover.oldFit _ member).trans_eq hin.symm) (cover.newFit _ member)
  have hsize : s.size+inc < 2^w := (le_max_right ..).trans_lt hroom
  exact ⟨(le_max_left ..).trans_lt hroom,bound.1.trans_lt hsize,bound.2.1.trans_lt hsize⟩

/-- Exact guard of the arithmetic command once the public operands denote this physical row.
The expanded local record capacity pays for both additions at the selected output site. -/
theorem command_room (r : LayerRow p v) (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v)) {w : ℕ}
    (hroom : localRecords outN true (nextPrior e p bin perm positive first q prior)
      (nextPayload e p bin perm positive first q payload) test < 2^w)
    (x : Arg → ℕ) (hrow : command x = (cutRow r).record s) :
    1 < 2^w ∧ x .work+(x .oldBase+x .clip) < 2^w ∧ x .extent+x .newBase < 2^w := by
  have room := (retained_extent_le e p bin perm positive first q v s prior payload hin hwork test hv).trans_lt hroom
  have bounds := slice_emit_room e p bin perm binName positive first q v oldID nextID portID r s hin room
  have left : x .work+(x .oldBase+x .clip) = s.work+(cutRow r).oldStart :=
    congrArg (fun z : Record => match z with | .equal _ _ a _ => a.base | _ => 0) hrow
  have right : x .extent+x .newBase = s.size+(cutRow r).newStart :=
    congrArg (fun z : Record => match z with | .equal _ _ _ b => b.base | _ => 0) hrow
  exact ⟨bounds.1,left ▸ bounds.2.1,right ▸ bounds.2.2⟩

end Layer
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerActive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 (prettyPrint := false) "src" => inputs e oldF newF cut work extent occupied portUsed successor

variable {x : σ → Bool}

/-- Boolean predicate applied to the actual enable wire and owner word of a rectangular slot. -/
noncomputable def selectedAt (key : ℕ) (r : Row old D np) : Bool :=
  (src).eval x (r,.inl ()) && decide (value (fun j => (src).eval x (r,.inr (.inl j))) = key)

theorem owner (r : Row old D np) :
    value (fun j => (src).eval x (r,.inr (.inl j))) = value (x ∘ oldF.ptr (endpoint r)) := by
  simp only [inputs,Frame.subst_eval,source_owner,tableFields,table,Frame.withInput_eval_inl,Function.comp_def]

theorem edge_live (i : Fin old) (b : Band D) (side : Bool) :
    (src).eval x (.inl ((i,b),side),.inl ()) = true ↔ x (occupied i) = true ∧
      (side = true ∨ value (x ∘ oldF.ptr (.inl (.inl i))) ≠ value (x ∘ oldF.ptr (.inl (.inr i)))) := by
  simp only [inputs,Frame.subst_eval,source_live,tableFields,table,Frame.withInput_eval_inl,Function.comp_def]

theorem port_live (i : Fin np) : (src).eval x (.inr i,.inl ()) = portUsed i := by
  simp only [inputs,Frame.subst_eval,source_port_live,tableFields]

variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (data : Views.EndpointData p.layout oldF siteID oldID portID x)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID)
variable (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID)

omit [Fintype P] in
include data used ports in
/-- A physical source is enabled for a retained site exactly when it is one of that
site's canonical names. The criterion handles all inactive holes and both ends of loops. -/
theorem selectedAt_iff (v : p.layout.Site) (r : Row old D np) :
    selectedAt e oldF newF cut work extent occupied portUsed successor (x:=x) (oldF.sites (siteID v)).val r = true ↔
      ∃ a, name p oldID portID v a = r := by
  simp only [selectedAt,Bool.and_eq_true,decide_eq_true_eq,owner]
  have eqSite (a b : p.layout.Site) :
      (oldF.sites (siteID a)).val = (oldF.sites (siteID b)).val ↔ a=b := by
    simp only [Fin.val_inj,oldF.sites.injective.eq_iff,siteID.injective.eq_iff]
  rcases r with ⟨⟨i,b⟩,side⟩ | i
  · rw [edge_live]
    constructor
    · rintro ⟨⟨alive,nonloop⟩,key⟩
      obtain ⟨z,rfl⟩ := (used _).mp alive
      rw [data.src,data.dst] at nonloop
      cases side
      · have hd := (eqSite _ _).mp ((data.dst z).symm.trans key)
        have hs : p.layout.src z ≠ v := by
          intro h; rcases nonloop with bad | diff
          · cases bad
          · exact diff ((eqSite _ _).mpr (h.trans hd.symm))
        refine ⟨.inl (⟨z,.inr hd⟩,b),?_⟩
        change Sum.inl ((oldID z,b),decide (p.layout.src z = v)) = _
        rw [decide_eq_false hs]
      · have hs := (eqSite _ _).mp ((data.src z).symm.trans key)
        refine ⟨.inl (⟨z,.inl hs⟩,b),?_⟩
        change Sum.inl ((oldID z,b),decide (p.layout.src z = v)) = _
        rw [decide_eq_true hs]
    · rintro ⟨⟨z,b'⟩ | u,eqn⟩
      · change Sum.inl ((oldID z.val,b'),decide (p.layout.src z.val = v)) = Sum.inl ((i,b),side) at eqn
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Prod.mk.inj (Sum.inl.inj eqn)
        have alive := (used _).mpr ⟨z.val,rfl⟩
        by_cases hs : p.layout.src z.val = v
        · exact ⟨⟨alive,.inl (decide_eq_true hs)⟩,by simpa [endpoint,edgeEnd,hs] using data.src z.val⟩
        · have hd := z.property.resolve_left hs
          have hn : value (x ∘ oldF.ptr (.inl (.inl (oldID z.val)))) ≠
              value (x ∘ oldF.ptr (.inl (.inr (oldID z.val)))) := by
            rw [data.src,data.dst]; exact fun h => hs (((eqSite _ _).mp h).trans hd)
          exact ⟨⟨alive,.inr hn⟩,by simpa [endpoint,edgeEnd,hs,hd] using data.dst z.val⟩
      · cases eqn
  · rw [port_live]
    constructor
    · rintro ⟨alive,key⟩
      obtain ⟨a,rfl⟩ := (ports _).mp alive
      have h := (eqSite _ _).mp ((data.attach a).symm.trans key)
      exact ⟨.inr ⟨a,h⟩,rfl⟩
    · rintro ⟨⟨z,b'⟩ | u,eqn⟩
      · cases eqn
      · change Sum.inr (portID u.val) = Sum.inr i at eqn
        obtain rfl := Sum.inr.inj eqn
        exact ⟨(ports _).mpr ⟨u.val,rfl⟩,by simpa [endpoint,u.property] using data.attach u.val⟩

include data used ports in
/-- Stable filtering of the actual circuit's flags and pointer keys returns the exact
local ordered rectangle names, with each eligible slot once. -/
theorem selectedAt_names (v : p.layout.Site) :
    let keep := selectedAt e oldF newF cut work extent occupied portUsed successor (x:=x) (oldF.sites (siteID v)).val
    ((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm =
      List.ofFn (fun i => name p oldID portID v (index p oldID portID v i)) :=
  filtered_names p oldID portID v _ (selectedAt_iff e oldF newF cut work extent occupied portUsed successor
    p siteID oldID portID data used ports v)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoundCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.PublicEndpoints.Successor
open Crossing BankCircuit

theorem power_le {x l p j : ℕ} (hx : x ≤ l) (hl : 1 ≤ l) (hj : j ≤ p) :
    x^j ≤ l^p := (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hl hj)

theorem offset_lanes (b k w : ℕ) :
    (k+w)*3 + ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) +
      b^2*(24*(w+b)+1) ≤ 200*(b+k+w+1)^3 := by ring_nf; omega

theorem padding (m : ℕ) : 2^(Nat.clog 2 m) ≤ 2*(m+1) := by
  by_cases hm : m = 0
  · simp [hm]
  · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero hm)).le.trans (by omega)

theorem counts_costs {σ : Type*} {A : Type} [Fintype σ] [Fintype A] {M k w l s : ℕ}
    (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k))
    (hl : 1 ≤ l) (hs : 3 ≤ s) (words : Nat.clog 2 (Fintype.card A+M)+k+w+1 ≤ l) :
    let Q := Fintype.card A+M+1
    (PublicPopulation.offsets p).size ≤ 1+400*Q*l^s ∧
      (PublicPopulation.frame p code).size ≤ 400*Q*l^s ∧
      2*Q*PublicPopulation.laneCost (Nat.clog 2 (Fintype.card A+M)) k w ≤ 400*Q*l^s := by
  intro Q
  let b := Nat.clog 2 M
  have hb : b ≤ Nat.clog 2 (Fintype.card A+M) := Nat.clog_mono_right _ (Nat.le_add_left _ _)
  have h3 := power_le (show b+k+w+1 ≤ l by omega) hl hs
  have hq : 2^b ≤ 2*Q := (padding M).trans (by dsimp [Q]; omega)
  have h : (PublicPopulation.offsets p).size ≤ 1 + 2*Q*(200*l^s) :=
    (PublicPopulation.offsets_size p).trans (Nat.add_le_add_left
      (Nat.mul_le_mul hq ((offset_lanes _ _ _).trans (Nat.mul_le_mul_left 200 h3))) 1)
  have hc := (PublicPopulation.laneCost_le (Nat.clog 2 (Fintype.card A+M)) k w).trans
    (Nat.mul_le_mul_left 200 (power_le words hl hs))
  have sort : 2*Q*PublicPopulation.laneCost (Nat.clog 2 (Fintype.card A+M)) k w ≤ 400*Q*l^s :=
    (Nat.mul_le_mul_left _ hc).trans_eq (by ring)
  have hp := PublicPopulation.frame_size p code
  simp only [Fintype.card_fin,Nat.add_comm M (Fintype.card A)] at hp
  exact ⟨h.trans_eq (by ring), hp.trans sort, sort⟩

theorem guard_cost (t w l p : ℕ) (hl : 1 ≤ l) (hw : w+Nat.clog 2 (t+1)+1 ≤ l) (hp : 2 ≤ p) :
    guardBudget t w ≤ ((t+1)+(2*t+1)*100+33)*l^p := by
  let W := w+Nat.clog 2 (t+1)
  have h1 : W ≤ l^p := by simpa only [pow_one] using power_le (j := 1) (show W ≤ l from by omega) hl (show 1 ≤ p from by omega)
  have h2 := power_le (show W+1 ≤ l from hw) hl hp
  have hpos := Nat.one_le_pow p l hl
  change (t+1)*W + (2*t+1)*(100*(W+1)^2) + (30*W+3) ≤ _
  nlinarith only [Nat.mul_le_mul_left (t+1) h1, Nat.mul_le_mul_left ((2*t+1)*100) h2,
    h1,hpos]

/-- Concrete single-round estimate, with constants before the variable level, seed and port
types. The incoming site batch is charged separately and can be shared across all outputs. -/
theorem round_cost_polylog {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (C E C' E' G H : ℕ) :
    ∃ F s : ℕ, ∀ {A : Type} {σ : Type*} [Fintype A] [Fintype σ] (M V k w d l : ℕ)
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)), 1 ≤ l → d+1 ≤ l →
      Nat.clog 2 (Fintype.card A+M)+k+w+1 ≤ l → w+Nat.clog 2 (e.count+1)+1 ≤ l →
      let a := Fintype.card A
      roundSourceCost a D M k w C E C' E' e.count (PublicPopulation.offsets p).size (PublicPopulation.frame p code).size +
        ((1+siteCapacity e V a)*G*(d+1)^H + (cost e M a w + 3*edgeCapacity e M a)) ≤ (V+M+a+1)*F*l^s := by
  let s := max (max E E') (max H 3)
  let b := Fintype.card (Band D)
  let f := Fintype.card (Band D × Bool)
  let v := Fintype.card (TemplateSite e)
  let z := Fintype.card (TemplateEdge e)
  let ops := ∑ u : TemplateEdge e, BankCircuit.nodeBudget e u
  let guard := (e.count+1)+(2*e.count+1)*100+33
  let scatter := 400+2+C+1+PoolCircuit.endpointNodes D*100+1+f*400
  let src := 401+scatter+b*48+1+b*3300+(1+D*400)+(400+2+C')+(1+guard)+3
  let geom := (2+v)*G + (3+(2*D+1)*3*(2*StaticTerminalCircuit.nodeBudget e*100+256)+4*ops*100) +
    3*(3*(2*D+1)+z)
  refine ⟨src+geom,s,?_⟩
  intro A σ _ _ M V k w d l pins code hl hd hw hg a
  let N := V+M+a+1
  let L := l^s
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hL : 1 ≤ L := Nat.one_le_pow s l hl
  have ha : a ≤ N := by dsimp [N]; omega
  have hM : M ≤ N := by dsimp [N]; omega
  have hV : V ≤ N := by dsimp [N]; omega
  have hab : a+M+1 ≤ N := by dsimp [N]; omega
  have h3 : 3 ≤ s := by dsimp [s]; omega
  have hw' : w+1 ≤ l := by omega
  have h₁ : w ≤ L := by simpa only [pow_one] using power_le (j := 1) (show w ≤ l from by omega) hl (show 1 ≤ s from by omega)
  have h₂ : (w+1)^2 ≤ L := power_le hw' hl (by omega)
  have hE : (w+1)^E ≤ L := power_le hw' hl (by dsimp [s]; omega)
  have hE' : (w+1)^E' ≤ L := power_le hw' hl (by dsimp [s]; omega)
  have hH : (d+1)^H ≤ L := power_le hd hl (by dsimp [s]; omega)
  obtain ⟨offset,pop,sort⟩ := counts_costs pins code hl h3 hw
  have hq : 400*(a+M+1)*L ≤ 400*N*L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 400 hab)
  have ho : (PublicPopulation.offsets pins).size ≤ 401*N*L :=
    (offset.trans (Nat.add_le_add_left hq 1)).trans (by nlinarith only [Nat.mul_pos hN hL])
  have hpop := pop.trans hq
  have hsort := sort.trans hq
  have one : 1 ≤ N*L := Nat.mul_pos hN hL
  have Aprod (t : ℕ) {x : ℕ} (hx : x ≤ L) : a*(t*x) ≤ N*(t*L) :=
    Nat.mul_le_mul ha (Nat.mul_le_mul_left t hx)
  have Mprod (t : ℕ) {x : ℕ} (hx : x ≤ L) : M*t*x ≤ N*t*L :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hM) hx
  have hsc : PoolCircuit.scatterCost a M D C E k w ≤ scatter*N*L := by
    unfold PoolCircuit.scatterCost
    dsimp only [scatter,f]
    nlinarith only [hsort, one, Aprod C hE, Aprod (PoolCircuit.endpointNodes D*100) h₂,
      Nat.mul_le_mul_left (Fintype.card (Band D × Bool)) hsort]
  have hg' := guard_cost e.count w l s hl hg (by omega)
  have hguard : a*guardBudget e.count w ≤ N*(guard*L) := Nat.mul_le_mul ha hg'
  have haL : a ≤ N*L := ha.trans (Nat.le_mul_of_pos_right _ hL)
  have hs : roundSourceCost a D M k w C E C' E' e.count (PublicPopulation.offsets pins).size
      (PublicPopulation.frame pins code).size ≤ src*N*L := by
    unfold roundSourceCost
    dsimp only [src,b]
    nlinarith only [ho,hsc,Mprod (Fintype.card (Band D)*48) h₁,one,
      Mprod (Fintype.card (Band D)*3300) h₂,Nat.mul_le_mul_left D hsort,hpop,Aprod C' hE',hguard,haL]
  have hsite : 1+siteCapacity e V a ≤ (2+v)*N := by
    change 1+(V+a*v) ≤ _
    nlinarith only [hN,hV,Nat.mul_le_mul_right v ha]
  have hgeo := Nat.mul_le_mul (Nat.mul_le_mul_right G hsite) hH
  have hterm : 1+3*w ≤ 4*L := by omega
  have hnodes : 2*StaticTerminalCircuit.nodeBudget e*(100*(w+1)^2)+64*(1+3*w) ≤
      (2*StaticTerminalCircuit.nodeBudget e*100+256)*L := by
    nlinarith only [Nat.mul_le_mul_left (2*StaticTerminalCircuit.nodeBudget e*100) h₂,hterm]
  have htcost := Nat.mul_le_mul (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right (2*D+1) hM)) hnodes
  have hcost : cost e M a w ≤ (3+(2*D+1)*3*(2*StaticTerminalCircuit.nodeBudget e*100+256)+4*ops*100)*N*L := by
    change 3 + M*(2*D+1)*3*(2*StaticTerminalCircuit.nodeBudget e*(100*(w+1)^2)+64*(1+3*w)) +
      a*(4*ops*(100*(w+1)^2)) ≤ _
    nlinarith only [one,htcost,Aprod (4*ops*100) h₂]
  have hedge : edgeCapacity e M a ≤ (3*(2*D+1)+z)*N := by
    rw [edgeCapacity_eq]
    change 3*(2*D+1)*M+z*a ≤ _
    nlinarith only [Nat.mul_le_mul_left (3*(2*D+1)) hM,Nat.mul_le_mul_left z ha]
  have heL := hedge.trans (Nat.le_mul_of_pos_right _ hL)
  change _ ≤ N*(src+geom)*L
  dsimp only [geom]
  nlinarith only [hs,hgeo,hcost,heL]

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBirthOperandBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Inherited InheritedBank CellAddresses BankSite BankJoint BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev L := (output e p bin perm positive first q).layout
local notation "G" => L e p bin perm positive first q


/-- The genuine expanded record cap on every tile of the selected crossing. -/
abbrev BirthTileCap {T : Type*} (tile : (L e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ) : Prop :=
  ∀ t, localRecords G true (Sum.elim prior (fun _ => 0))
    (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
    (fun v => tile v = t) ≤ M

variable {T : Type*} (tile : (L e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : BirthTileCap e p bin perm positive first q tile prior payload M)

variable (a : S) {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns) (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)


end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedEndpointTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

/-- Select the endpoint and metadata pins of a physical field table from a
common source that also exposes the old operands and histogram. -/
def Fields.mapPins {s e p c d k w : ℕ} {σ τ : Type*} (F : Fields s e p c d k w σ) (select : σ → τ) :
    Fields s e p c d k w τ where
  sites := F.sites
  cells := F.cells
  owner i := select ∘ F.owner i
  ptr i := select ∘ F.ptr i
  edgeWidth i := select ∘ F.edgeWidth i
  auxWidth i := select ∘ F.auxWidth i
  portWidth i := select ∘ F.portWidth i

/-- Change only the types of the scheduled site and cable rectangles. -/
def Fields.castRect {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') : Fields V' E' np C d k w σ := by
  subst V'; subst E'
  exact f

end Packing.CellAddressCircuit

namespace Packing.Inherited.Views

open Crossing Shortening Shortening.PublicEndpoints Cover Epoch PackedHistoryCircuit.Normalized CellAddressCircuit ParseBatchSort
open scoped Classical BorderVNP.Epoch.Cube

variable {D V E np C d k w lev : ℕ} {P K σ : Type} {bits : P → ℕ}
variable (p saved : PlacedPack D P bits K (Cube D) lev) (dir : Directory p V E) (names : Directory saved V E)
variable (F : Fields V E np C d k w σ) (port : P ↪ Fin np)

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows InheritedProfile ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

variable {A B I σ : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype σ] {w : ℕ}

/-- Read a fixed arithmetic expression at each requested source row, sharing
the circuit that produced all the input words. -/
theorem exists_words (source : Frame σ (A × I × Fin w)) (row : B → A) (expr : B → WidthExpr I) :
    ∃ f : Frame σ (B × Fin w), f.size ≤ source.size + 1 + (∑ b, (expr b).nodes) * (100*(w+1)^2) ∧
      ∀ x b, let args := fun i => value (fun j => source.eval x (row b,i,j))
        (expr b).Fits w args → value (fun j => f.eval x (b,j)) = (expr b).eval args := by
  let leaf (b : B) := ((expr b).frame w).subst (Frame.initial (fun i : I × Fin w => (row b,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let pick (i : B × Fin w) : Σ _ : B, Fin w := ⟨i.1,i.2⟩
  refine ⟨(joint.select pick).subst source,?_,?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      show (leaf b).size ≤ (expr b).nodes * (100*(w+1)^2) by
        simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr b).frame_size w
    rw [← Finset.sum_mul] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    omega
  · intro x b args h
    let bits := fun i : I × Fin w => source.eval x (row b,i)
    have hb : (fun j => ((joint.select pick).subst source).eval x (b,j)) = ((expr b).frame w).eval bits := by
      funext j
      simp [pick,he,leaf,bits]
      congr 1
      funext i
      simp
    rw [hb]
    exact (expr b).frame_value w bits h

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- One complete template's arithmetic cost is fixed by the crossing identity. -/
noncomputable def birthNodes := ∑ v : TemplateSite e, (PoolCircuit.scaleExpr (workCount e v) (workScale e v)).nodes

/-- The immutable origin, terminal and paid work fields are computed directly
from the branch's matched count and selected histogram. -/
theorem exists_birth (counts : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ ((A × TemplateSite e) × Fin w), f.size ≤ counts.size + 1 +
      Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ x a v, let cnt := fun i => value (fun j => counts.eval x (a,i,j))
        intrinsicWork e (cnt none) (cnt ∘ some) v < 2^w →
        value (fun j => f.eval x ((a,v),j)) = intrinsicWork e (cnt none) (cnt ∘ some) v := by
  let expr (z : A × TemplateSite e) := PoolCircuit.scaleExpr (workCount e z.2) (workScale e z.2)
  obtain ⟨f,hs,hf⟩ := exists_words counts Prod.fst expr
  refine ⟨f,?_,?_⟩
  · simpa only [expr,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,birthNodes] using hs
  · intro x a v cnt fit
    have eval : (expr (a,v)).eval cnt = intrinsicWork e (cnt none) (cnt ∘ some) v := by
      simp only [expr,PoolCircuit.scale_eval,intrinsicWork]
      cases workCount e v <;> rfl
    rw [← eval] at fit ⊢
    apply hf x (a,v)
    apply PoolCircuit.scale_fits w cnt (workCount e v) (workScale e v) (value_lt _)
    simpa only [expr,PoolCircuit.scale_eval] using fit

/-- A frame covers a live word in each genuine row and produces zero at
every unused slot of the same fixed rectangle. -/
structure Covers {V : Type*} {s : ℕ} (id : V ↪ Fin s) (n : V → ℕ) (f : Frame σ (Fin s × Fin w))
    (x : σ → Bool) : Prop where
  live : ∀ v, value (fun j => f.eval x (id v,j)) = n v
  hole : ∀ i, i ∉ Set.range id → value (fun j => f.eval x (i,j)) = 0

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedPaidEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedProfile
open scoped Classical

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)


local notation3 (prettyPrint := false) "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 (prettyPrint := false) "ws" => PaidBox.widths (e.net a) v





omit [NeZero D] in
/-- Work in the compiler is exactly the two input and staging blocks of the paid program. -/
theorem raw_work (j : ℕ) (hist : Fin e.count → ℕ) :
    intrinsicWork e j hist tag₀ = work ws (hist a) := by
  change 2*(∑ r,ws r)*hist a = hist a*(∑ r,ws r)+hist a*(∑ r,ws r)
  ring

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedSeedCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint CellAddresses
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Intrinsic seed work is covered by the full expanded physical charge. -/
theorem intrinsic_work_le (j : ℕ) (h : Fin e.count → ℕ) (total : ∑ i,h i = j) (v : TemplateSite e) :
    intrinsicWork e j h v ≤ BankCharges.volume e j h v := by
  rcases v with ⟨⟩ | t | ⟨i,v⟩
  · exact (work_profile e j h total (.inl ())).le
  · exact (work_profile e j h total (.inr t)).le
  · rw [PaidSite.raw_work]
    change h i*PaidBox.arity e i v + h i*PaidBox.arity e i v ≤ h i*(1+2*PaidBox.arity e i v)
    ring_nf
    omega

variable [NeZero D] {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
local notation3 (prettyPrint := false) "G₀" => (output e p bin perm positive first q).layout

variable {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)

include cap in
/-- Every virtual-cell incidence bank is bounded by the actual physical tile cap. -/
theorem incoming_le_cap (v : (G₀).Site) : incoming G₀ v ≤ M := by
  let prev : (G₀).Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : (G₀).Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  have h := wireCapacity_le G₀ id v prev pay
  exact h.trans ((OAI.Computability.BorderVNP.Epoch.localRecords_mono G₀ true prev pay (fun u hu => congrArg tile (show u = v from hu))).trans (cap (tile v)))

include cap in
/-- Full work and physical input slab, including loops, fit the chosen word budget. -/
theorem seed_slab_le (a : S) (v : TemplateSite e) :
    intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
      incoming G₀ (seedSite e p bin perm positive first q a v) ≤ BankCharges.bound e*M+M := by
  have hw := BankCharges.site_le e p bin perm positive first q tile prior payload M cap a v
  exact Nat.add_le_add ((intrinsic_work_le e _ _ (profileCounts_total e _ q a) v).trans ((Nat.le_add_left _ _).trans hw))
    (incoming_le_cap e p bin perm positive first q tile prior payload M cap _)

variable {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

include cap in
/-- Each actual intrinsic location field of the frozen public seed encoder fits that same slab bound. -/
theorem relative_location_le (a : S) (z : Σ v : TemplateSite e, Location e v) :
    relativeRaw e p bin perm positive first q a edgeID portID (.inr z) ≤ BankCharges.bound e*M+M := by
  rcases z with ⟨v,(_ | _ | r)⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases hr : reference e v r with
    | none => simp [relativeRaw,hr]
    | some pair =>
      obtain ⟨u,side⟩ := pair
      rw [relative_raw_ref e p bin perm positive first q a edgeID portID v r u side hr]
      have hv := reference_site e p bin perm positive first q a v r u side hr
      apply (Nat.add_le_add_left _ _).trans (seed_slab_le e p bin perm positive first q tile prior payload M cap a v)
      cases side
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inr rfl⟩).trans_eq (congrArg (incoming G₀) hv))
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inl rfl⟩).trans_eq (congrArg (incoming G₀) hv))

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedBirthRawFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork Word CellAddressCircuit CellAddressPhysical

open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n s k u C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

noncomputable def zeroIDs : Frame σ (Fin (siteCapacity e s n) × Fin w) :=
  (OAI.Computability.BorderVNP.Packing.BankJoint.zero (σ := σ)).select (fun _ => ())

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C285 := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u)
variable (cell : (G_C285 e p bin perm positive first q).Site → Fin C) (aux : (G_C285 e p bin perm positive first q).Site → ℕ)
local notation3 (prettyPrint := false) "G₀" => G_C285 e p bin perm positive first q
local notation3 (prettyPrint := false) "sID" => siteRows e p oldSite seed
local notation3 (prettyPrint := false) "eID" => outputRows e p bin perm positive first q oldEdge seed
variable {x : σ → Bool} (rep : Represents (G_C285 e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (G_C285 e p bin perm positive first q) v < 2^w)

include rep room in
theorem source_adjust (a : S)
    (hcount : ∀ i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val)
    (r : Raw e) :
    let base := rawWord e seed s k counts (Views.frame F) (zeroIDs (s := s) (n := n) e) x a
    (adjust e r).eval base = relativeRaw e p bin perm positive first q a eID portID r := by
  intro base
  have hc (i : Option (Fin e.count)) : base (.inl i) = i.elim (blocks p.layout bin perm m a) (q a).val := hcount i
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact hc i
  · rfl
  · rfl
  · cases hr : reference e v b with
    | none => simp [adjust,relativeRaw,hr,WidthExpr.eval]
    | some pair =>
      obtain ⟨z,src⟩ := pair
      have he : base (.inr ⟨v,some (some b)⟩) = newEnd e p bin perm positive first q a eID portID z src := by
        cases src
        · simp only [base,rawWord,hr]
          change value (fun j => (Views.frame F).eval x (.inl (.inl (.inr (edgeSlot e k (seed a) z))),j)) = _
          rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
          exact Views.dest_value F G₀ cell aux sID eID portID rep room _
        · simp only [base,rawWord,hr]
          change value (fun j => (Views.frame F).eval x (.inl (.inl (.inl (edgeSlot e k (seed a) z))),j)) = _
          rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
          exact Views.source_value F G₀ cell aux sID eID portID rep room _
      simp only [adjust,hr,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval,hc,he,relativeRaw,Option.elim_some,
        intrinsicWork]

omit rep room in
theorem relative_fit (a : S) (hcount : ∀ i, value (fun j => counts.eval x (a,i,j)) =
    i.elim (blocks p.layout bin perm m a) (q a).val)
    (fit : ∀ v, intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
      incoming G₀ (seedSite e p bin perm positive first q a v) < 2^w) (r : Raw e) :
    relativeRaw e p bin perm positive first q a eID portID r < 2^w := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact (hcount i).symm.trans_lt (value_lt _)
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · cases hr : reference e v b with
    | none => simp [relativeRaw,hr]
    | some pair =>
      obtain ⟨z,src⟩ := pair
      have hv := reference_site e p bin perm positive first q a v b z src hr
      have hf := fit v
      rw [relative_raw_ref e p bin perm positive first q a eID portID v b z src hr]
      apply Nat.lt_of_le_of_lt (Nat.add_le_add_left _ _) hf
      cases src
      · apply (Nat.le_add_right _ _).trans ((wireEnd_le G₀ eID portID _ ⟨.inr (.inr ⟨a,z⟩),.inr rfl⟩).trans_eq _)
        exact congrArg (incoming G₀) hv
      · apply (Nat.le_add_right _ _).trans ((wireEnd_le G₀ eID portID _ ⟨.inr (.inr ⟨a,z⟩),.inl rfl⟩).trans_eq _)
        exact congrArg (incoming G₀) hv

/-- One finite gate list gives all immutable origin, terminal and paid raw fields.
It is chosen before the pack, masks, accepted histogram and address interpretation. -/
theorem exists_relativeRawFrame :
    ∃ f : Frame σ (S × Raw e × Fin w), f.size ≤ counts.size+(Views.frame F).size+3+
      Fintype.card S*(adjustNodes e*(100*(w+1)^2)) ∧
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
      (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
      (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
      let G := (output e p bin perm positive first q).layout
      let site := siteRows e p oldSite seed
      let edge := outputRows e p bin perm positive first q oldEdge seed
      ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
        (∀ v, incoming G v < 2^w) → ∀ a,
          (∀ i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          (∀ v, intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
            incoming G (seedSite e p bin perm positive first q a v) < 2^w) →
          ∀ r, value (fun j => f.eval x (a,r,j)) = relativeRaw e p bin perm positive first q a edge portID r := by
  let ids := zeroIDs (σ := σ) (s := s) (n := n) (w := w) e
  let base := install e seed s k counts (Views.frame F) ids
  obtain ⟨f,hs,hf⟩ := exists_adjustFrame e w base
  refine ⟨f,?_,?_⟩
  · have hi : ids.size ≤ 1 := by
      change ((OAI.Computability.BorderVNP.Packing.BankJoint.zero (σ := σ)).select _).size ≤ 1
      rw [Frame.select_size]
      exact OAI.Computability.BorderVNP.Packing.BankJoint.zero_size
    have hb := install_size e seed s k counts (Views.frame F) ids
    change base.size ≤ _ at hb
    omega
  · intro P _ bits p bin perm positive first q oldSite oldEdge portID G site edge cell aux x rep room a hcount fit r
    have hr := source_adjust e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep room a hcount r
    have he := hf x a r
    dsimp only at hr he
    rw [funext (install_value e seed s k counts (Views.frame F) ids x a)] at he
    rw [hr] at he
    exact he (relative_fit e seed counts p bin perm positive first q oldEdge portID a hcount fit r)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedResourceRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- The width installed on every directed neighbor channel of the wired grid. -/
noncomputable def seedChannelWidth (n r q depth : ℕ) :=
  cableWidth (Fin q → Deck (depth+2)) (endpointBudget (r*n) (batchVolume n r) (GridHosts.tileCount q depth))
    (q*(1+3*depth^3))

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeAssembly
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

variable {R B R' B' σ : Type*} {d k : ℕ} (S : Schema R B) (T : Schema R' B')

/-- Parallel physical array. Old records and field-bit references keep their original
within-child order, and each child receives its own disjoint rectangle. -/
def Schema.parallel (k : ℕ) : Schema (Fin k × R) (Fin k × B) where
  rows := (List.finRange k).flatMap fun i => S.rows.map (i,·)
  tags z := S.tags z.2
  width z := S.width z.2
  pin z j u := (z.1,S.pin z.2 j u)

/-- Renaming between the parallel public rectangle's pins and the individual child arrays. -/
def parallelPin : Pins (Fin k × R) (Fin k × B) d → Fin k × Pins R B d
  | .inl (⟨i,r⟩,z) => (i,.inl (r,z))
  | .inr ⟨i,b⟩ => (i,.inr b)

/-- Concatenate two physical row blocks. The first block's observation order
precedes the second, even when both contribute to a single site. -/
def Schema.append : Schema (R ⊕ R') (B ⊕ B') where
  rows := S.rows.map Sum.inl ++ T.rows.map Sum.inr
  tags := Sum.elim S.tags T.tags
  width := Sum.elim S.width T.width
  pin
    | .inl r,j,u => .inl (S.pin r j u)
    | .inr r,j,u => .inr (T.pin r j u)

/-- The chronological splice is a fixed relabeling of pins. -/
def appendPin : Pins (R ⊕ R') (B ⊕ B') d → Pins R B d ⊕ Pins R' B' d
  | .inl (.inl r,z) => .inl (.inl (r,z))
  | .inl (.inr r,z) => .inr (.inl (r,z))
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr b) => .inr (.inr b)

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- Put a carried child pin array into the concrete parallel tape without a gate. -/
noncomputable def parallelFramePins (f : Frame σ (Fin k × Pins R B d)) : Frame σ (Pins (Fin k × R) (Fin k × B) d) :=
  f.select parallelPin

/-- Combine the physical emitters for two successive immutable blocks. -/
noncomputable def appendFrame (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) :
    Frame σ (Pins (R ⊕ R') (B ⊕ B') d) := (parallelFrame f g).select appendPin

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRekey
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B V T : Type*} {d d' n : ℕ} (S : Schema R B)

/-- An immutable block contributes an ordered sequence of marked records at each real site.
Its row order and relocation fields remain visible before the block is appended. -/
structure Schema.Block (x : Pins R B d → Bool) (key : V → ℕ) (records : V → List (List (Kind × ℕ))) : Prop where
  /-- Every enabled physical row is owned by a real site. -/
  owners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = key v
  /-- A stable scan gives every individual record, in the order of its marked fields. -/
  atSite : ∀ v, S.atSite x (key v) = records v

variable {x : Pins R B d → Bool} {key : V → ℕ} {records : V → List (List (Kind × ℕ))}

variable [Fintype R] [Fintype B] (old : Fin n ↪ Fin (2^d)) (new : Fin n ↪ Fin (2^d'))

noncomputable def keys : Frame (Pins R B d) (R × Fin d') :=
  PackedLookup.lookup (layout (Fin n) R) old (fun v => fixed (new v)) (fun r j => .input (.inl (r,.inr j)))

def rekeyPin : Pins R B d' → Pins R B d ⊕ (R × Fin d')
  | .inl (r,.inl ()) => .inl (.inl (r,.inl ()))
  | .inl (r,.inr j) => .inr (r,j)
  | .inr b => .inl (.inr b)

/-- Translate all physical owner words in one batch. Presence bits and the immutable payload
are forwarded directly, including fields whose stored width differs from the new key width. -/
noncomputable def rekey : Frame (Pins R B d) (Pins R B d') :=
  (keys (R := R) (B := B) old new).withInput.select rekeyPin

/-- Size of the stable site-key translation for a single inherited rectangle. -/
theorem rekey_size : (rekey (R := R) (B := B) old new).size ≤ lookupCost n (Fintype.card R) d d' := by
  have h := queries_size (layout (Fin n) R) (fun u => fixed (σ := Pins R B d) (old u))
    (fun u => fixed (new u)) (fun r j => .input (.inl (r,.inr j)))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [rekey,Frame.select_size,Frame.withInput_size,keys,PackedLookup.lookup,lookupCost,Fintype.card_fin,
    Nat.mul_one] using h

theorem owner_rekey (z : Pins R B d → Bool) (r : R) (v : Fin n) (hv : owner z r = (old v).val) :
    owner ((rekey old new).eval z) r = (new v).val := by
  simp only [owner,rekey,Frame.select_eval,rekeyPin,Frame.withInput_eval_inr,keys]
  let request := fun (a : R) (j : Fin d) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (Sum.inl (a,Sum.inr j)) : VPVNP.VerifierNetwork.Expr (Pins R B d))
  have h := PackedLookup.lookup_value (layout (Fin n) R) old (fun u => fixed (new u)) request z r v hv
  exact h.trans (fixed_value z _)

/-- Translating the owner keys preserves every per-site list and all its record boundaries.
Only true owners are required to have valid old keys. -/
theorem Schema.Block.rekey {sites : V ↪ Fin n} (h : S.Block x (fun v => (old (sites v)).val) records) :
    S.Block ((FrozenTape.rekey old new).eval x) (fun v => (new (sites v)).val) records := by
  constructor
  · intro r hr active
    obtain ⟨v,hv⟩ := h.owners r hr (by simpa [FrozenTape.rekey,rekeyPin] using active)
    exact ⟨v,owner_rekey old new _ r _ hv⟩
  · intro v
    rw [← h.atSite v,Schema.atSite,Schema.atSite]
    apply List.filterMap_congr
    intro r hr
    have active : (FrozenTape.rekey old new).eval x (.inl (r,.inl ())) = x (.inl (r,.inl ())) := by
      simp [FrozenTape.rekey,rekeyPin]
    have read : S.read ((FrozenTape.rekey old new).eval x) r = S.read x r := by
      simp [Schema.read,FrozenTape.rekey,rekeyPin]
    by_cases en : x (.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := h.owners r hr en
      simp only [active,en,true_and,owner_rekey old new _ r _ hu,hu,Fin.val_inj,new.injective.eq_iff,
        old.injective.eq_iff,read]
    · simp [active,en]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
local notation3 (prettyPrint := false) "G" => (output e p bin perm positive first q).layout
local notation3 (prettyPrint := false) "nextSite" => siteRows e p siteID seed
local notation3 (prettyPrint := false) "nextID" => outputRows e p bin perm positive first q oldID seed
local notation3 (prettyPrint := false) "src" => inputs e oldF newF cut work extent occupied portUsed successor
local notation3 (prettyPrint := false) "F" => tableFields e oldF occupied portUsed successor
variable {x : σ → Bool} (oldData : Views.EndpointData p.layout oldF siteID oldID portID x)
variable (newData : Views.EndpointData (output e p bin perm positive first q).layout newF
  (siteRows e p siteID seed) (outputRows e p bin perm positive first q oldID seed) portID x)
variable (oldFits : ∀ v, incoming p.layout v < 2^w) (newFits : ∀ v, incoming (output e p bin perm positive first q).layout v < 2^w)
variable (states : p.layout.Site → Site)
variable (workRead : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
variable (extentRead : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
variable (cuts : ∀ z b a, value (fun j => cut.eval x ((oldID z,b),a,j)) =
  a.read (priorDescriptor (m := m) p bin perm binName z b))
variable (success : ∀ i, x (successor i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q oldID seed))

local notation3 (prettyPrint := false) "st" => (table e oldF newF cut work extent).eval x

omit [NeZero D] [Field K] [Fintype P] [Fintype σ] in
include oldData in
/-- The source-first name of a real local interval points to its actual owner. -/
theorem named_pointer (v : p.layout.Site) (r : LayerRow p v) :
    value (x ∘ oldF.ptr (endpoint (name p oldID portID v r))) = (oldF.sites (siteID v)).val := by
  rcases r with ⟨z,b⟩ | u
  · change value (x ∘ oldF.ptr (edgeEnd (oldID z.val) (decide (p.layout.src z.val = v)))) = _
    by_cases h : p.layout.src z.val = v
    · simpa [edgeEnd,h] using oldData.src z.val
    · have hd := z.property.resolve_left h
      simpa [edgeEnd,h,hd] using oldData.dst z.val
  · change value (x ∘ oldF.ptr (.inr (portID u.val))) = _
    simpa only [u.property] using oldData.attach u.val

/-- Numeric values emitted at a fixed rectangle slot by the assembled sparse reader. -/
noncomputable def readArgs (r : Row old D np) (a : Arg) := value (fun j => (src).eval x (r,.inr (.inr (a,j))))

omit [NeZero D] in
theorem readArgs_eq (r : Row old D np) (a : Arg) :
    readArgs e oldF newF cut work extent occupied portUsed successor (x := x) r a = argValue e F st r a := by
  simp only [readArgs,inputs,Frame.subst_eval,source_value]

local notation3 (prettyPrint := false) "args" => readArgs e oldF newF cut work extent occupied portUsed successor (x := x)
local notation3 (prettyPrint := false) "sl" => layerSlice e p bin perm binName positive first q

omit [NeZero D] [Fintype P] in
include oldData workRead extentRead in
theorem site_prefixes (v : p.layout.Site) (r : LayerRow p v) :
    args (name p oldID portID v r) .work = (states v).work ∧
    args (name p oldID portID v r) .extent = (states v).size := by
  let u := endpoint (name p oldID portID v r)
  have hu := named_pointer oldF p siteID oldID portID oldData v r
  have hw := prefix_value oldF work x (siteID v) u hu
  have ht := prefix_value oldF extent x (siteID v) u hu
  simp only [readArgs_eq,argValue,tableFields,Function.comp_def,table,Frame.withInput_eval_inr,parallelFrame_eval_inr,
    parallelFrame_eval_inl]
  exact ⟨hw.trans (workRead v),ht.trans (extentRead v)⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
include oldData newData oldFits newFits cuts success in
theorem slice_args (v : p.layout.Site) (r : LayerRow p v) :
    let nr := name p oldID portID v r
    let slice := sl v oldID nextID portID r
    args nr .oldBase + args nr .clip = slice.oldStart ∧
      args nr .newBase = slice.newStart ∧ args nr .width = slice.width := by
  intro nr slice
  rcases r with ⟨z,b⟩ | u
  · let side := decide (p.layout.src z.val = v)
    let new := oldBandWire e p bin perm positive first q v z b
    let desc := priorDescriptor (m := m) p bin perm binName z.val b
    let sel := (z.val,b) ∈ (partition p.layout bin perm m).selected
    have hs : x (successor (bandCandidate e seeds 0 (oldID z.val) b)) = true ↔ sel :=
      (success _).trans (candidate_zero e p bin perm positive first q oldID seed z.val b)
    let address : End (edgeCapacity e old seeds) np :=
      if sel then edgeEnd (bandCandidate e seeds (if side then 0 else 1) (oldID z.val) b) true
      else edgeEnd (bandCandidate e seeds 2 (oldID z.val) b) side
    have addr : address = edgeEnd (nextID new.val) (decide ((G).src new.val = .inl v)) :=
      chosen_end e p bin perm positive first q oldID seed v z b
    have hn : value (fun j => (Views.frame newF).eval x (.inl address,j)) = wireStart G nextID portID (.inl v) new := by
      rw [addr]
      exact Views.incident_value G newF nextSite nextID portID newData newFits (.inl v) new
    have ho := Views.incident_value p.layout oldF siteID oldID portID oldData oldFits v z
    have hc : value (fun j => cut.eval x ((oldID z.val,b),.start,j)) = desc.localStart := cuts z.val b .start
    have hw : value (fun j => cut.eval x ((oldID z.val,b),.span,j)) = desc.span := cuts z.val b .span
    simp only [nr,slice,layerSlice,readArgs_eq,name,Function.Embedding.coeFn_mk,argValue,endpoint,tableFields,
      table,Function.comp_def,Frame.withInput_eval_inr,Frame.withInput_eval_inl,parallelFrame_eval_inr,parallelFrame_eval_inl,
      Sum.elim_inl,hs]
    refine ⟨congrArg₂ (· + ·) ho hc,?_,hw⟩
    by_cases hsel : sel <;> simpa only [address,hsel,ite_true,ite_false,side,new] using hn
  · have ho := Views.attached_value p.layout oldF siteID oldID portID oldData oldFits v u
    have hn := Views.attached_value G newF nextSite nextID portID newData newFits (.inl v)
      (portOfOld e p bin perm positive first q v u)
    simp only [nr,slice,layerSlice,readArgs_eq,name,Function.Embedding.coeFn_mk,argValue,endpoint,tableFields,
      table,Function.comp_def,Frame.withInput_eval_inr,Frame.withInput_eval_inl,parallelFrame_eval_inr,parallelFrame_eval_inl,
      Sum.elim_inr,Nat.add_zero]
    exact ⟨ho,hn,oldData.port u.val⟩

include oldData newData oldFits newFits workRead extentRead cuts success in
/-- The emitted command is precisely the site's genuine retained clipped record, in
its immutable local coordinates. -/
theorem input_command (v : p.layout.Site) (r : LayerRow p v) :
    command (args (name p oldID portID v r)) =
    (sl v oldID nextID portID r).record (states v) := by
  have hh := site_prefixes e oldF newF cut work extent occupied portUsed successor p siteID oldID portID oldData states
    workRead extentRead v r
  have hv := slice_args e oldF newF cut work extent occupied portUsed successor p bin perm binName positive first q
    siteID oldID portID seed oldData newData oldFits newFits cuts success v r
  dsimp only at hv
  simp only [command,Slice.record,hh.1,hh.2,hv.1,hv.2.1,hv.2.2]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerFreeze
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Public output of one fixed-slot inherited row. -/
abbrev Output (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Fin 9 × Fin w))

variable {D m s old np seeds C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 (prettyPrint := false) "src₀" => inputs e oldF newF cut work extent occupied portUsed successor

/-- The structural source assumptions name only upstream physical fields and local
size bounds. Site tables and branch profiles remain universally quantified. -/
structure RealInputs {P : Type*} {A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
    (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool) : Prop where
  /-- The old endpoint and width pins correspond to this sparse physical presentation. -/
  previous : Views.EndpointData p.layout oldF siteID oldID portID x
  /-- The successor endpoint and width pins name the actual chosen sewn branch. -/
  current : Views.EndpointData (output e p bin perm positive first q).layout newF (siteRows e p siteID seed)
    (outputRows e p bin perm positive first q oldID seed) portID x
  /-- No virtual old-site incidence array overflows the word field. -/
  oldFits : ∀ v, incoming p.layout v < 2^w
  /-- No virtual successor incidence array overflows the field. -/
  newFits : ∀ v, incoming (output e p bin perm positive first q).layout v < 2^w
  /-- The site-work directory stores the full persistent old work. -/
  workRead : ∀ v, value (x ∘ work (siteID v)) = (states v).work
  /-- The extent column stores the old site's work and current incidence. -/
  extentRead : ∀ v, value (x ∘ extent (siteID v)) = (states v).size
  /-- Values furnished by the actual clipped interval pass. -/
  cuts : ∀ z b a, value (fun j => cut.eval x ((oldID z,b),a,j)) =
    a.read (priorDescriptor (m := m) p bin perm binName z b)
  /-- Occupancy of the complete successor edge directory. -/
  success : ∀ i, x (successor i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q oldID seed)
  /-- The old intrinsic program has the canonical incoming extent. -/
  incomingSize : ∀ v, (states v).incoming = incoming p.layout v
  /-- Cumulative payload accounts for the old work. -/
  oldWork : ∀ v, (states v).work ≤ payload v
  /-- Every retained site belongs to a true expanded tile within the word field. -/
  room : ∀ v : p.layout.Site, ∃ test : (output e p bin perm positive first q).layout.Site → Prop,
    test (.inl v) ∧ localRecords (output e p bin perm positive first q).layout true
      (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test < 2^w

/-- One gate list freezes all old interval commands for every accepted geometric
branch. The evaluator receives only current physical registers and the two
site-prefix lookups. Each active slot emits exactly nine tagged packet fields. -/
theorem exists_frozen :
    ∃ f : Frame σ (Row old D np × Output d w),
      f.size ≤ (table e oldF newF cut work extent).size +
        Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) + 1 +
        Fintype.card (Row old D np)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (src₀).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (src₀).eval x (r,.inr (.inl j))) ∧
      ∀ {P : Type*} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A] (p : Pack D P bits K)
        (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
        (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
        (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
        (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool),
        RealInputs e oldF newF cut work extent successor p bin perm binName positive first q
          siteID oldID portID seed states prior payload x →
        ∀ (v : p.layout.Site) (r : LayerRow p v),
          let row := name p oldID portID v r
          let newID := outputRows e p bin perm positive first q oldID seed
          let slice := layerSlice e p bin perm binName positive first q v oldID newID portID r
          List.ofFn (fun i => (kind i,value (fun j => f.eval x (row,.inr (.inr (i,j)))))) =
            marked (slice.record (states v)) := by
  obtain ⟨f,hf,hactive,howner,fields⟩ := emit d w (src₀)
  refine ⟨f,?_,hactive,howner,?_⟩
  · have hs := inputs_size e oldF newF cut work extent occupied portUsed successor
    omega
  · intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h v r row newID slice
    have hr := input_command e oldF newF cut work extent occupied portUsed successor p bin perm binName positive first q
      siteID oldID portID seed h.previous h.current h.oldFits h.newFits states h.workRead h.extentRead h.cuts h.success v r
    obtain ⟨test,hv,cap⟩ := h.room v
    have fits := command_room e p bin perm binName positive first q v oldID newID portID r (states v)
      prior payload (h.incomingSize v) (h.oldWork v) test hv cap _ hr
    exact (fields x row fits.1 fits.2.1 fits.2.2).trans (congrArg marked hr)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNineWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.NineWords

open VPVNP.VerifierNetwork ParseBatchSort

variable {R σ : Type*} {d w : ℕ}

/-- The public source order and the nine static relocation roles of interval commands. -/
def schema (rows : List R) (w : ℕ) : Schema R (R × Fin 9 × Fin w) where
  rows := rows
  tags _ := List.ofFn Layer.kind
  width _ := w
  pin r i j := (r,i,j)

/-- Coordinate wiring from a frozen tape pin to its scalar, flag, or owner in the interval frame. -/
def pin : Pins R (R × Fin 9 × Fin w) d → R × Layer.Output d w
  | .inl (r,.inl ()) => (r,.inl ())
  | .inl (r,.inr j) => (r,.inr (.inl j))
  | .inr (r,i,j) => (r,.inr (.inr (i,j)))

variable [Fintype σ] [Fintype R] (f : Frame σ (R × Layer.Output d w))

/-- Present the nine-word emitter as a frozen tape without copying any gate. -/
noncomputable def adapt : Frame σ (Pins R (R × Fin 9 × Fin w) d) := f.select pin

/-- Relabeling the output pins adds no gates. -/
@[simp] theorem adapt_size : (adapt f).size = f.size := by simp [adapt]

/-- The frozen schema reads the nine emitted fields with their actual relocation roles. -/
theorem read (rows : List R) (x : σ → Bool) (r : R) :
    (schema rows w).read ((adapt f).eval x) r =
      List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) := by
  apply List.ext_getElem
  · simp only [Schema.read,schema,List.length_ofFn]
  · intro i _ _
    simp only [Schema.read,schema,List.getElem_ofFn,adapt,Frame.select_eval,pin]
    apply Prod.ext
    · change (List.ofFn Layer.kind)[i]'_ = _
      rw [List.getElem_ofFn]
    · rfl

theorem filterRead {A B : Type*} (rows : List A) (en : A → Bool) (get : A → B) :
    (rows.filterMap fun r => if en r then some (get r) else none) = (rows.filter en).map get := by
  induction rows with
  | nil => rfl
  | cons r rows ih => cases h : en r <;> simp [h,ih]

/-- Filter the actual owner and enable pins and read every scalar of each resulting row.
The outer list retains all command boundaries. -/
theorem atSite (rows : List R) (x : σ → Bool) (key : ℕ) :
    (schema rows w).atSite ((adapt f).eval x) key =
      (rows.filter (fun r => f.eval x (r,.inl ()) &&
        decide (value (fun j => f.eval x (r,.inr (.inl j))) = key))).map
        (fun r => List.ofFn fun i => (Layer.kind i,value fun j => f.eval x (r,.inr (.inr (i,j))))) := by
  rw [← filterRead,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  simp only [owner,adapt,Frame.select_eval,pin,Bool.and_eq_true,decide_eq_true_eq]
  congr 2
  exact read f rows x r

end Packing.Inherited.FrozenTape.NineWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBottomRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Bottom

open CellSparse ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {V : Type} [Fintype V] (rows : V → List Record) (holes width : ℕ)

/-- Genuine record slots, indexed in their site's original order, plus unused reservations. -/
abbrev Row := (Σ v, Fin (rows v).length) ⊕ Fin holes

/-- The exact scalar tags and values of a live row; no fields are stored for a hole. -/
def fields : Row rows holes → List (Kind × ℕ)
  | .inl ⟨v,i⟩ => marked (rows v)[i.val]
  | .inr _ => []

/-- A scalar bit of an actual frozen row. -/
abbrev Payload := Σ r : Row rows holes, Fin (fields rows holes r).length × Fin width

noncomputable def siteList := List.ofFn ((Fintype.equivFin V).symm)

def siteRows (v : V) : List (Row rows holes) :=
  (List.finRange (rows v).length).map (fun i => .inl ⟨v,i⟩)

/-- Static relocation roles and bit locations of the original public record block. -/
noncomputable def schema : Schema (Row rows holes) (Payload rows holes width) where
  rows := (siteList (V := V)).flatMap (siteRows rows holes) ++ (List.finRange holes).map Sum.inr
  tags r := (fields rows holes r).map Prod.fst
  width _ := width
  pin r i j := ⟨r,⟨i.val,by simpa only [List.length_map] using i.isLt⟩,j⟩

variable {d : ℕ} (id : V ↪ Fin (2^d))

/-- Output assignment for the public schema. Unused row keys are encoded as zero. -/
noncomputable def assignment : Pins (Row rows holes) (Payload rows holes width) d → Bool
  | .inl (.inl _,.inl _) => true
  | .inl (.inr _,.inl _) => false
  | .inl (.inl ⟨v,_⟩,.inr j) => (numberWords d).symm (id v) j
  | .inl (.inr _,.inr _) => false
  | .inr ⟨r,i,j⟩ => (numberWords width).symm (Fin.ofNat (2^width) (fields rows holes r)[i.val].2) j

/-- The real two-gate nonuniform leaf frame with public output wiring. -/
noncomputable def frame {σ : Type*} [Fintype σ] :
    Frame σ (Pins (Row rows holes) (Payload rows holes width) d) :=
  ((Frame.initial (_root_.id : σ → σ)).step (fun b : Bool => .const b)).select (assignment rows holes width id)

end Packing.Inherited.FrozenTape.Bottom

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedExtent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Word

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

variable (work : Frame σ (Fin s × Fin w))

noncomputable def operands : Frame σ (Fin s × Bool × Fin w) :=
  (parallelFrame work (Views.frame F)).select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (z.1,z.2.2)

/-- Fixed arithmetic circuit producing every work-plus-incoming width at once.
Endpoint pins suffice to determine the incidence area before any staging
columns or owning cells have been assigned. -/
theorem exists_extent : ∃ f : Frame σ (Fin s × Fin w),
    f.size ≤ work.size + (Views.frame F).size + 1 + s*3*(100*(w+1)^2) ∧
    ∀ x i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b := by
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  obtain ⟨f,hs,hf⟩ := exists_words (operands F work) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [operands,expr,WidthExpr.nodes] using hs
  · intro x i a b fit
    let args := fun t => value (fun j => (operands F work).eval x (i,t,j))
    have ha : args false = a := by simp [args,a,operands]
    have hb : args true = b := by simp [args,b,operands]
    have hev : expr.eval args = a+b := by simp [expr,WidthExpr.eval,Op.apply,ha,hb]
    rw [← hev]
    apply hf x i
    exact ⟨value_lt _,value_lt _,(show expr.eval args < 2^w from hev.trans_lt fit)⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkRouting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork BankJoint
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {σ B : Type*} {A : Type} [Fintype σ] [Fintype A] [Fintype B] {s n w : ℕ}

/-- Pad a publicly named source table to its full rectangle. Every missing
row uses the same zero gate, independently of its number of pins. -/
noncomputable def pad (name : A ↪ Fin n) (f : Frame σ (A × B)) : Frame σ (Fin n × B) :=
  (parallelFrame f OAI.Computability.BorderVNP.Packing.BankJoint.zero).select fun z =>
    if h : z.1 ∈ Set.range name then .inl (h.choose,z.2) else .inr ()

theorem pad_size (name : A ↪ Fin n) (f : Frame σ (A × B)) : (pad name f).size ≤ f.size+1 := by
  simpa [pad] using Nat.add_le_add_left (OAI.Computability.BorderVNP.Packing.BankJoint.zero_size (σ := σ)) f.size

theorem pad_live (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (a : A) (j : B) :
    (pad name f).eval x (name a,j) = f.eval x (a,j) := by
  have h : name a ∈ Set.range name := ⟨a,rfl⟩
  simp only [pad,Frame.select_eval,dite_eq_left h,parallelFrame_eval_inl,name.injective h.choose_spec]

theorem pad_hole (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (i : Fin n)
    (hi : i ∉ Set.range name) (j : B) : (pad name f).eval x (i,j) = false := by
  simp only [pad,Frame.select_eval,dite_eq_right hi,parallelFrame_eval_inr,OAI.Computability.BorderVNP.Packing.BankJoint.zero,Frame.step_eval,StatementCircuit.Expr.eval]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (seed : A ↪ Fin n) (old : Frame σ (Fin s × Fin w))
variable (birth : Frame σ ((A × TemplateSite e) × Fin w))

noncomputable def seeded := pad seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))

/-- Concatenate the old extents and the actual birth work in precisely the
same row order as the physical sewn network. -/
noncomputable def route : Frame σ (Fin (siteCapacity e s n) × Fin w) :=
  (parallelFrame old (seeded e seed birth)).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr r =>
      let h := finProdFinEquiv.symm r
      .inr (h.1,(Fintype.equivFin (TemplateSite e)).symm h.2,z.2)

theorem route_size : (route e seed old birth).size ≤ old.size+birth.size+1 := by
  have h := pad_size seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))
  simp only [Frame.select_size] at h
  simp only [route,Frame.select_size,parallelFrame_size,seeded]
  omega

theorem route_old (x : σ → Bool) (v : Fin s) (j : Fin w) :
    (route e seed old birth).eval x (finSumFinEquiv (.inl v),j) = old.eval x (v,j) := by
  simp [route]

theorem route_birth (x : σ → Bool) (a : A) (v : TemplateSite e) (j : Fin w) :
    (route e seed old birth).eval x (siteSlot e s (seed a) v,j) = birth.eval x ((a,v),j) := by
  simp only [route,siteSlot,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,pad_live]

/-- For any sparse set of old sites, the routed words cover the same live
rows as the physical site names. -/
theorem route_covers {P : Type} {bits : P → ℕ} (p : Pack D P bits K) (siteID : p.layout.Site ↪ Fin s)
    (x : σ → Bool) (prev : p.layout.Site → ℕ) (fresh : A → TemplateSite e → ℕ)
    (hp : Covers siteID prev old x)
    (hf : ∀ a v, value (fun j => birth.eval x ((a,v),j)) = fresh a v) :
    Covers (siteRows e p siteID seed) (Sum.elim prev fun z => fresh z.1 z.2) (route e seed old birth) x := by
  constructor
  · rintro (v | ⟨a,v⟩)
    · change value (fun j => (route e seed old birth).eval x (finSumFinEquiv (.inl (siteID v)),j)) = prev v
      simpa only [route_old] using hp.live v
    · change value (fun j => (route e seed old birth).eval x (siteSlot e s (seed a) v,j)) = fresh a v
      simpa only [route_birth] using hf a v
  · intro i hi
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
    cases u with
    | inl i =>
      have hv : i ∉ Set.range siteID := by rintro ⟨v,rfl⟩; exact hi ⟨.inl v,rfl⟩
      simpa only [route_old] using hp.hole i hv
    | inr r =>
      obtain ⟨⟨a,k⟩,rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨v,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective k
      have ha : a ∉ Set.range seed := by rintro ⟨b,rfl⟩; exact hi ⟨.inr ⟨b,v⟩,rfl⟩
      simpa only [route,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,
        pad_hole _ _ _ _ ha] using OAI.Computability.BorderVNP.Packing.BankJoint.false_word (w := w)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkRound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open InheritedProfile BankJoint ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s n ne np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
variable (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)
variable (oldID : p.layout.Site ↪ Fin s)
local notation3 (prettyPrint := false) "G₀" => (output e p bin perm positive first q).layout
variable (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

local notation3 (prettyPrint := false) "installed" => roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
  edgeID portID old cuts

/-- For every physical site, its program's literal work prefix is exactly the
routed previous extent or the template work computed from this histogram. -/
theorem installed_work (v : (G₀).Site) : (installed v).work =
    Sum.elim (fun t => (old t).size) (fun z => intrinsicWork e (blocks p.layout bin perm m z.1) (q z.1).val z.2) v := by
  rcases v with t | ⟨a,⟨⟩ | t | ⟨i,t⟩⟩
  · rfl
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inl ())).symm
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inr t)).symm
  · exact (PaidSite.raw_work e i t _ _).symm

variable {σ : Type*} [Fintype σ] (prev : Frame σ (Fin s × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))

/-- Construct the actual work table using only the previous extent words and
the current matched/profile count words. The gates precede every choice of
physical pack, saved histogram, cut ordering and installed site program. -/
theorem exists_round :
    ∃ f : Frame σ (Fin (siteCapacity e s n) × Fin w),
      f.size ≤ prev.size + counts.size + 2 + Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
        (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ) (oldID : p.layout.Site ↪ Fin s)
        {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
        (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice) (x : σ → Bool),
        let state := roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
          edgeID portID old cuts
        Covers oldID (fun v => (old v).size) prev x →
        (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
        (∀ v, (state v).size < 2^w) → Covers (siteRows e p oldID seed) (fun v => (state v).work) f x := by
  obtain ⟨born,hs,hborn⟩ := exists_birth e counts
  refine ⟨route e seed prev born,?_,?_⟩
  · have h := route_size e seed prev born
    omega
  · intro P _ bits p bin perm positive first q binName position oldID ne np edgeID portID old cuts x state hp hc room
    let newWork (a : A) (v : TemplateSite e) := intrinsicWork e (blocks p.layout bin perm m a) (q a).val v
    have hwork (v) : (state v).work = Sum.elim (fun t => (old t).size) (fun z => newWork z.1 z.2) v :=
      installed_work e seed p bin perm positive first q binName position oldID edgeID portID old cuts v
    have hnew (a : A) (v : TemplateSite e) : value (fun j => born.eval x ((a,v),j)) = newWork a v := by
      have h := hborn x a v
      dsimp only [Function.comp_def] at h
      simp only [hc,Option.elim_none,Option.elim_some] at h
      apply h
      have hwork' := hwork (.inr ⟨a,v⟩)
      change (state (.inr ⟨a,v⟩)).work = newWork a v at hwork'
      exact hwork'.symm.trans_lt ((Nat.le_add_right _ _).trans_lt (room (.inr ⟨a,v⟩)))
    exact (funext hwork).symm ▸ route_covers e seed prev born p oldID x (fun t => (old t).size) newWork hp hnew

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork Word

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : Fields s m n C d k w σ) (work : Frame σ (Fin s × Fin w))

/-- The current generation stores the work prefix and full extent in each
named site row. The work gates and incidence scan are run only once. -/
theorem exists_directory :
    ∃ f : Frame σ (Fin s × Bool × Fin w),
      f.size ≤ work.size + (Views.frame F).size + 1 + s*3*(100*(w+1)^2) ∧
      (∀ x i j, f.eval x (i,false,j) = work.eval x (i,j)) ∧
      ∀ x i, let a := value (fun j => work.eval x (i,j))
        let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
        a+b < 2^w → value (fun j => f.eval x (i,true,j)) = a+b := by
  let args := operands F work
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  obtain ⟨add,hs,hf⟩ := exists_words (Frame.initial (id : Fin s × Bool × Fin w → _)) id (fun _ => expr)
  let pick (z : Fin s × Bool × Fin w) : (Fin s × Bool × Fin w) ⊕ (Fin s × Fin w) :=
    if z.2.1 then .inr (z.1,z.2.2) else .inl z
  let f := (add.withInput.select pick).subst args
  have cost : add.size ≤ 1+s*3*(100*(w+1)^2) := by simpa [expr,WidthExpr.nodes] using hs
  refine ⟨f,?_,?_,?_⟩
  · simp only [f,args,operands,Frame.subst_size,Frame.select_size,Frame.withInput_size,parallelFrame_size]
    omega
  · intro x i j
    simp [f,pick,args,operands]
  · intro x i a b fit
    let env (t : Bool) := value (fun j => args.eval x (i,t,j))
    have ha : env false = a := by simp [env,args,a,operands]
    have hb : env true = b := by simp [env,args,b,operands]
    have he : expr.eval env = a+b := by simp [expr,WidthExpr.eval,Op.apply,ha,hb]
    have h := hf (args.eval x) i
    simp only [Frame.initial_eval,id_eq] at h
    have hg : expr.Fits w env := ⟨value_lt _,value_lt _,he.trans_lt fit⟩
    simpa only [f,pick,Frame.subst_eval,Frame.select_eval,ite_true,Frame.withInput_eval_inr] using (h hg).trans he

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkBottom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing BottomRepeat BottomReports InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C d k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (N : Network D A bits)

variable {σ : Type*} [Fintype σ] (occupied : Fin s → Bool)

/-- Length-only padding on the fixed original site rectangle. The same two
literal wires supply every bit of all rows. -/
noncomputable def bottomPad (w amount : ℕ) : Frame σ (Fin s × Fin w) :=
  (constants σ).select fun z => constPins w (if occupied z.1 then amount else 0) z.2

variable (F : Fields s m n C d k w σ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : A ↪ Fin n)
variable (copies capFine capReport : ℕ)


local notation3 (prettyPrint := false) "stride" v => bottomStride (capFine+incoming N v) capReport

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedSeedPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (first : Fin D × Bool) (hm : 0 < m) {S : Type} [Fintype S] {n s k u C d h w : ℕ}
    (seed : S ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

include hm in
/-- A single bounded gate list emits every intrinsic seed packet, using the
real histogram and cell pointer/width columns on every admissible input. -/
theorem exists_seedPackets :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          ∀ a (z : Output e first),
            value (fun j => f.eval x (a,z,j)) =
              (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edge portID) z.1))[z.2.val]?.getD 0 := by
  obtain ⟨source,hs,he⟩ := exists_relativeRawFrame e seed F counts
  obtain ⟨f,hf,run⟩ := exists_packetFrame e first w source
  refine ⟨f,?_,?_⟩
  · simp only [Nat.add_mul,Nat.mul_add] at hf ⊢
    omega
  · intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hcount prior payload M cap room a z
    let U := BankCharges.bound e*M+M
    have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
    have hU : U < 2^w := (Nat.lt_succ_self U).trans_le (Nat.le_mul_of_pos_left _ hpos) |>.trans room
    have hi : ∀ v, incoming G v < 2^w := fun v =>
      (incoming_le_cap e p bin perm positive first q cell prior payload M cap v).trans_lt ((Nat.le_add_left _ _).trans_lt hU)
    have hv := he p bin perm positive first q oldSite oldEdge portID cell aux x rep hi a (hcount a)
      (fun v => (seed_slab_le e p bin perm positive first q cell prior payload M cap a v).trans_lt hU)
    let raw := relativeRaw e p bin perm positive first q a edge portID
    have wordRoom : addressCoefficient e first * (max (BankCharges.bound e*M) U+1) < 2^w := by
      rwa [max_eq_right (Nat.le_add_right _ _)]
    obtain ⟨hfit,words⟩ := fits_physical e first p bin perm positive q hm cell prior payload M cap a raw (fun _ => rfl)
      (relative_location_le e p bin perm positive first q cell prior payload M cap edge portID a) wordRoom
    have h := run x a
    dsimp only at h
    rw [funext hv] at h
    exact h hfit z (words z)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end


