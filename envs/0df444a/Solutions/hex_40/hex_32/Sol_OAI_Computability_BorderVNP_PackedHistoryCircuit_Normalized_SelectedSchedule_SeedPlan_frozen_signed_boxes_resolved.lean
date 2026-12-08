-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan.frozen_signed_boxes_resolved
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:23:01.903472+00:00
-- url     : https://prove2.me/submissions/dd2d4371-2632-48e9-b131-df22712af0ae

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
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
-- OAI.Computability.BorderVNP.ShortenAdaptiveFlatten
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing
open scoped BigOperators

/-- The child and local ordinal give the row-major flat port exactly. -/
theorem portEquiv_succ (k : ℕ) (P : Type) (b : ℕ) (i : Fin k) (p : Port k P b) :
    portEquiv k P (b+1) (i,p) = (copyIndex k b (i,(portEquiv k P b p).1),(portEquiv k P b p).2) := rfl

variable {D k : ℕ} {P : Type} {bits : P → ℕ} {R : Type*}

end Shortening.Adaptive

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

variable {S layout cap offset}
variable (step : Step S layout cap offset)

/-- A leaf address is computed by placing its child rectangle at the public
offset and then applying the same lookup to the remaining digits. -/
theorem flatOffset_succ (offset : ℕ → Fin k → ℕ) (n : ℕ) (j : Fin k) (u : Fin (k^n)) :
    flatOffset offset (n+1) (copyIndex k n (j,u)) = offset n j + flatOffset offset n u := by
  simp only [flatOffset,Equiv.symm_apply_apply]

variable (S) (read : ∀ n, A n → Port k P n → ℕ) (offset)
    (next : ∀ n (hn : n < b) c (q : (S.choose n hn c).Index) j p,
      read (n+1) ((S.choose n hn c).term q) (j,p) = offset n j + read n (c j) p)

include next in
/-- A row read directly from each complete state follows the fixed child
offsets down its attained history. The original leaves may have different
physical layouts and assigned row numbers. -/
theorem assignedRows (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (p : Port k P n) :
    let z := portEquiv k P n p
    read n (state S n hn (leavesEquiv k _ n flat) q) p =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    obtain ⟨j,p⟩ := p
    let hl := Nat.lt_of_succ_le hn
    let child := fun j : Fin k => fun u => flat (copyIndex k n (j,u))
    let c := fun j => state S n hl.le (leavesEquiv k _ n (child j)) (q.1 j)
    have hs := next n hl c q.2 j p
    have hc := ih hl.le (child j) (q.1 j) p
    dsimp only at hc ⊢
    rw [portEquiv_succ,flatOffset_succ]
    exact hs.trans ((congrArg (offset n j + ·) hc).trans (Nat.add_assoc ..).symm)

include next in
/-- The final row in the physical history on the specified flat leaves,
read using the public copy number and original port. -/
theorem assignedRows_flat (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (z : Fin (k^n) × P) :
    read n (state S n hn (leavesEquiv k _ n flat) q) ((portEquiv k P n).symm z) =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 :=
  (assignedRows S offset read next n hn flat q ((portEquiv k P n).symm z)).trans
    (congrArg (fun y : Fin (k^n) × P => flatOffset offset n y.1 + read 0 (flat y.1) y.2)
      ((portEquiv k P n).apply_symm_apply z))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSubdivisionRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Epoch Cover Crossing CombiningStep PublicEndpoints PublicParallel Adaptive Packing
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ}

namespace Rows

variable {s : Shape} {N : Network D P bits}

/-- The `j`th equality site of a real cable is in its fixed reserved stripe. -/
theorem subdivide_inner (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (e : N.Edge) (j : Fin (r.interior e)) :
    ((old.subdivide r extra fits).site (.inr ⟨e,j⟩)).val =
      s.sites + (j.val + extra*(old.edge e).val) := rfl

end Rows
end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryPrivateSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical

attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

/-- Old work and the original program follow the genuine retained host of the public stage. -/
theorem privatePrograms_birth (v : (raw child).layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position
      ((normalizedStage e s q).site v)).birth = (old v.1 v.2).birth := rfl

end Stage

section Storage

variable {E : ℕ} {Q : Type} {widths : Q → ℕ} (p saved : PlacedPack D Q widths K I d)
    (edges : p.pack.layout.Edge ↪ Fin E) (stored : saved = p.dense edges)

omit [NeZero D] [Field K] in
/-- The site's birth program is carried by the very same saved host as the exterior ancestry. -/
theorem carryPrivatePrograms_birth {fin fin' : Fintype Q}
    (old : @Site.Programs D Q fin widths p.pack.layout) (v : p.pack.layout.Site) :
    (carryPrivatePrograms p saved edges stored (fin' := fin') old
      ((privateStorage p saved edges stored).site v)).birth = (old v).birth := by
  subst saved
  rfl

end Storage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames)

variable (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- The private birth program and exterior port lineage follow the same concrete saved host. -/
theorem savePrivatePrograms_birth (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (v : (raw (fun j => view i.val (c j))).layout.Site) :
    (F.savePrivatePrograms store rows number i c q old
      ((F.siteStorage store i c q).site ((normalizedStage e (F.stage i c) q).site v))).birth =
      (old v.1 v.2).birth :=
  (carryPrivatePrograms_birth _ _ _ _ _ _).trans
    ((F.stage i c).privatePrograms_birth e q old _ _ _ _ _ v)

/-- Every original private bank has exactly its original birth program at the actual
saved host of this full selected histogram. Newly inserted sites do not disturb its prefix. -/
theorem replayPrivatePrograms_birth (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (q : (F.system.histories n hn a).Index)
    (v : (parallelLeaves (fun x => (view 0 x).pack) n a).layout.Site) :
    (F.replayPrivatePrograms store rows number n hn a initial q
      ((normalizedAncestry F (F.siteStorage store) n hn a q).site v)).birth = (initial v).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let src (j : Fin k) (w : (children j).Site) := (initial ⟨j,w⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j w))
    let old := fun j : Fin k => F.replayPrivatePrograms store rows number n hl.le (a j) (src j) (q.1 j)
    let here := (normalizedAncestry F (F.siteStorage store) n hl.le (a v.1) (q.1 v.1)).site v.2
    exact (F.savePrivatePrograms_birth store rows number i c q.2 old ⟨v.1,here⟩).trans
      (ih hl.le (a v.1) (src v.1) (q.1 v.1) v.2)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionPrivatePrograms
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Every retained original site still points to its own original birth program. -/
theorem subdivide_birth (prior : Site.Programs N) :
    (subdividePrivatePrograms N route oldID newID portID prior (.inl v)).birth = (prior v).birth := rfl

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryFlatPrivateSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- The nested original site names resolve to the original private bank of that flat leaf. -/
theorem nestedPrivatePrograms_birth (n : ℕ) (flat : Fin (k^n) → X)
    (initial : ∀ i, Site.Programs (leaf (flat i)).layout)
    (v : (parallelLeaves leaf n (leavesEquiv k _ n flat)).layout.Site) :
    let u := originalNames leaf n flat v
    (nestedPrivatePrograms leaf n flat initial v).birth = (initial u.1 u.2).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨j,v⟩
    exact ih (fun z => flat (copyIndex k n (j,z))) (fun z => initial (copyIndex k n (j,z))) v

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

/-- The flat retained site of each original leaf still executes the private work fiber
of that leaf's very own birth program. -/
theorem flatPrivatePrograms_birth (j : Fin (k^rounds)) (v : (view 0 (flat j)).pack.layout.Site) :
    (F.flatPrivatePrograms store rows number flat initial q
      ((normalizedHosts F (namesStorage F store) flat q).site ⟨j,v⟩)).birth = (initial j v).birth := by
  let leaf := fun z => (view 0 z).pack
  let old := (originalNames leaf rounds flat).symm ⟨j,v⟩
  let src := nestedPrivatePrograms leaf rounds flat initial
  have saved : F.siteStorage store = namesStorage F store := rfl
  have h := F.replayPrivatePrograms_birth store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q old
  rw [saved] at h
  refine h.trans ?_
  have hb := nestedPrivatePrograms_birth leaf rounds flat initial old
  exact hb.trans (congrArg (fun u : (parallelPacks fun i => leaf (flat i)).layout.Site => (initial u.1 u.2).birth)
    ((originalNames leaf rounds flat).apply_symm_apply ⟨j,v⟩))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedProgramBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel CellSparse
open scoped Classical

/-- Every retained program has precisely its birth site's one-copy factor tables. -/
theorem Site.Retention.boxes_eq {a s : Site} (h : a.Retention s) : s.boxes = a.boxes := by
  induction h <;> first | rfl | assumption

/-- All stages of this lineage refer to the same immutable factor bodies. -/
theorem Site.Lineage.boxes_eq_birth {w : ℕ} (s : Site.Lineage w) : s.program.boxes = s.birth.boxes :=
  s.retention.boxes_eq

namespace BoxRoster

/-- Exact equality with the slot lookup used by the final sorted cell. -/
theorem Realizes.slots_eq {X : Type} {α : Type*} {s : ℕ} {row : X ↪ Fin s} {bodies : X → List α}
    {known : Fin s → List α} (h : Realizes row bodies known) (i : Fin s) :
    FinalCell.slots row bodies i = known i := by
  by_cases present : ∃ v, row v = i
  · obtain ⟨v,rfl⟩ := present
    rw [FinalCell.slots,Function.partialInv_left row.injective]
    exact (h.live v).symm
  · have hx : Function.partialInv row i = none := by
      cases he : Function.partialInv row i with
      | none => rfl
      | some v => exact (present ⟨v,(row.injective.isPartialInv v i).mp he⟩).elim
    rw [FinalCell.slots,hx,h.hole i present]
    rfl

/-- Reindex the padded public array along its scheduled capacity equality. -/
theorem Realizes.reindex {X α : Type*} {s t : ℕ} {a : X ↪ Fin s} {body : X → List α}
    {known : Fin s → List α} (h : Realizes a body known) (b : X ↪ Fin t) (f : Fin t ≃ Fin s)
    (eqn : ∀ v, f (b v) = a v) : Realizes b body (known ∘ f) := by
  constructor
  · intro v
    rw [Function.comp_apply,eqn,h.live]
  · intro r hr
    apply h.hole
    rintro ⟨v,hv⟩
    exact hr ⟨v,f.injective ((eqn v).trans hv)⟩

/-- Each old slot stays live or empty at its exact parallel site index. -/
theorem Realizes.parallel {α : Type*} {k s : ℕ} {X : Fin k → Type*} {row : ∀ j, X j ↪ Fin s}
    {body : ∀ j, X j → List α} {known : Fin k → Fin s → List α} (h : ∀ j, Realizes (row j) (body j) (known j)) :
    Realizes (parallelName row) (fun v => body v.1 v.2) (BoxRoster.parallel known) := by
  constructor
  · rintro ⟨j,v⟩
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,row j v))) = _
    rw [Equiv.symm_apply_apply]
    exact (h j).live v
  · intro i absent
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,r))) = []
    rw [Equiv.symm_apply_apply]
    apply (h j).hole
    rintro ⟨v,rfl⟩
    exact absent ⟨⟨j,v⟩,rfl⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

variable [NeZero D] {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (names : A → ℕ) {s n ne np : ℕ}
    (oldSite : p.layout.Site ↪ Fin s) (seed : A ≃ Fin n) {ns : ℕ}
    (used : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One actual physical combining step realizes the predetermined rectangle,
including all holes. No multiplicity or cable assignment enters its box roster. -/
theorem sewn_realizes (known : Fin s → List (List Factor)) (ho : Realizes oldSite (fun v => (old v).boxes) known) :
    let site := siteRows e p oldSite seed.toEmbedding
    Realizes site (fun v => (roundSites e p bin perm positive first q names number used edge port old cuts v).boxes)
      (sewn (n := n) e number known) := by
  intro site
  constructor
  · rintro (v|⟨a,t⟩)
    · have key : site (.inl v) = finSumFinEquiv (.inl (oldSite v)) := rfl
      simpa only [key,sewn,Equiv.symm_apply_apply,roundSites,Site.retain] using ho.live v
    · have key : site (.inr ⟨a,t⟩) = finSumFinEquiv (.inr (finProdFinEquiv (seed a,Fintype.equivFin _ t))) := rfl
      simp only [key,sewn,Equiv.symm_apply_apply]
      rcases t with ⟨⟩ | u | ⟨i,v⟩ <;> rfl
  · intro i hi
    obtain ⟨r,rfl⟩ := finSumFinEquiv.surjective i
    rcases r with r | z
    · rw [sewn,Equiv.symm_apply_apply]
      apply ho.hole
      rintro ⟨v,rfl⟩
      exact hi ⟨.inl v,rfl⟩
    · obtain ⟨⟨a,t⟩,rfl⟩ := finProdFinEquiv.surjective z
      obtain ⟨a,rfl⟩ := seed.surjective a
      obtain ⟨t,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective t
      exact (hi ⟨.inr ⟨a,t⟩,rfl⟩).elim

end BoxRoster
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing Shortening.PublicCapacity CellSparse
open scoped Classical

variable {D np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {s : Shape} (rows : Rows s N) (route : N.WireRoutes) (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)
    (ports : P ↪ Fin np) (prior : Site.Programs N) (known : Fin s.sites → List (List Factor))

/-- The genuine initial private program bank realizes the fixed extended roster. -/
theorem subdividePrivatePrograms_roster (old : Realizes rows.site (fun v => (prior v).program.boxes) known) :
    let dir := rows.subdivide route extra fits
    let prog := Subdivision.subdividePrivatePrograms N route rows.edge dir.edge ports prior
    Realizes dir.site (fun v => (prog v).program.boxes) (subdivided extra known) := by
  intro dir prog
  constructor
  · rintro (v|⟨e,j⟩)
    · have id : (dir.site (.inl v)).val = (rows.site v).val := rfl
      rw [subdivided,dite_eq_left (id.trans_lt (rows.site v).isLt)]
      exact old.live v
    · have large : ¬(dir.site (.inr ⟨e,j⟩)).val < s.sites := by
        dsimp only [dir]
        rw [Rows.subdivide_inner]
        omega
      rw [subdivided,dite_eq_right large]
      rfl
  · intro i hi
    unfold subdivided
    split
    · next h =>
      apply old.hole
      rintro ⟨v,hv⟩
      have eqn : (rows.site v).val = i.val := congrArg Fin.val hv
      exact hi ⟨.inl v,Fin.ext eqn⟩
    · rfl

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOriginalRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords

variable {a C cap d t entries : ℕ} {R B U V E : Type}

/-- Exactly the host in the original transmission schedule has this opaque box. -/
theorem originalBoxes_at (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor)) (j : Fin entries) :
    originalBoxes entry known (entry j) = [.inr j] := by simp [originalBoxes,Function.partialInv_left entry.injective]

variable (S : Schema R B) (L : Schema U V) (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Packing Normalized
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

/-- The routed input used by a normalized execution is the same original network and the
same integral move data passed to the public subdivision. Only its depth index is transported. -/
theorem actual_initial {D d j : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (level : j=d)
    (pack : init.pack=p) (routes : HEq init.routes r) : HEq z (r.initialPlacedPack hh) := by
  subst d
  subst p
  have eq := eq_of_heq routes
  subst r
  exact heq_of_eq init.realizes

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRoutingFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.CellAddressPhysical
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

theorem groupRow_pair {groups tiles : ℕ} (offset : Fin groups → ℕ) (z : Fin groups × Fin tiles) :
    groupRow offset (finProdFinEquiv z) = offset z.1+z.2.val := by simp [groupRow]

/-- A genuine original description selects the physical row of its surviving
site on every branch, independently of the intermediate motions. -/
theorem originalPin_value {groups tiles V : ℕ} (pos : 0<V) (offset : Fin groups → ℕ)
    (z : Fin groups × Fin tiles) (row : Fin V) (name : offset z.1+z.2.val = row.val) :
    originalPins pos offset (finProdFinEquiv z) = row := by
  have within : groupRow offset (finProdFinEquiv z) < V := (groupRow_pair offset z).trans name ▸ row.isLt
  exact Fin.ext (by rw [originalPins,dite_eq_left within]; exact (groupRow_pair offset z).trans name)

variable {D q d V E n C w b : ℕ} {I : Type} {Move σ : Type*} [Fintype I] [Fintype Move] [Fintype σ]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPrivateReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

variable (good : ∀ n (x : A n), Site.Programs (view n x).pack.layout → Prop)

set_option maxHeartbeats 1200000 in
/-- Induction through the literal existing replay. Each step uses the saved
programs of its selected children and its attained profile ordinal. -/
theorem replayPrivatePrograms_invariant
    (step : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout),
      (∀ j, good i.val (c j) (old j)) →
      good (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q old))
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (hleaf : LeavesWithin (view := view) good n a initial) (q : (F.system.histories n hn a).Index) :
    good n (RowTrace.state F.system n hn a q) (F.replayPrivatePrograms store rows number n hn a initial q) := by
  induction n with
  | zero => exact hleaf
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let c (j : Fin k) := RowTrace.state F.system n hl.le (a j) (q.1 j)
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n hl.le (a j)
      (subInitial (view := view) n a initial j) (q.1 j)
    apply step i c q.2 old
    intro j
    exact ih hl.le (a j) (subInitial (view := view) n a initial j) (hleaf j) (q.1 j)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryOuterPrivateSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- The private birth at the stored original host is unchanged by this layout equality. -/
theorem samePrivatePrograms_birth {N M : Network D P bits} (h : N = M) (old : Site.Programs N) (v : N.Site) :
    (samePrivatePrograms h old ((Retains.ofEq h).site v)).birth = (old v).birth := by
  subst M
  rfl

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- The subdivision of the actual child still exposes the same original birth at its retained endpoint. -/
theorem installedPrivatePrograms_birth (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.installedPrivatePrograms rows c old i
      ((enrichedInstalledHosts (E.run c).flat (E.run c).initialSites (E.run c).originalPack i).site v)).birth =
      (old i v).birth := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let atOld := (Retains.ofEq orig).site v
  let installed := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)
  exact (samePrivatePrograms_birth saved installed (.inl atOld)).trans
    ((Subdivision.subdivide_birth a.pack.layout (a.routes.routes S.radius) atOld raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)).trans
      (samePrivatePrograms_birth orig (old i) v))

/-- The child bank's birth is preserved at its actual final host after this entire epoch. -/
theorem privatePrograms_birth (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.privatePrograms rows c old number q ((enrichedEpochHosts (E.run c) E.saveNames q).site ⟨i,v⟩)).birth =
      (old i v).birth :=
  (E.F.flatPrivatePrograms_birth E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old)
    q i _).trans (E.installedPrivatePrograms_birth rows c old i v)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- Every original child birth is retained on the host traced by this true outer step. -/
theorem stepPrivatePrograms_birth {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (q : (M.epoch n c).Index)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (M.stepPrivatePrograms rows number hn c old q ((enrichedStepHosts M hn c q).site ⟨i,v⟩)).birth =
      (old i v).birth := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y) (g : hosts y)
      (h : ∀ j : y.Index, (f j ((g j).site ⟨i,v⟩)).birth = (old i v).birth) :
      ∀ j : z.Index, ((Eq.mpr (congrArg family he) f) j (((Eq.mpr (congrArg hosts he) g) j).site ⟨i,v⟩)).birth =
        (old i v).birth := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    (fun j => (M n hn).privatePrograms_birth (rows n hn) c old number j i v) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- At the actual host of every nested original site the complete outer history
preserves the intrinsic birth program of that site's original bottom copy. -/
theorem historyPrivatePrograms_birth (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index)
    (v : (parallelLeaves (fun _ : Unit => bottom.val.pack) n (leavesEquiv (fan S) Unit n fun _ => ())).layout.Site) :
    (M.historyPrivatePrograms rows number bottom base n hn q ((enrichedNestedHosts M bottom n hn q).site v)).birth =
      (base (originalNames (fun _ : Unit => bottom.val.pack) n (fun _ => ()) v).2).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    let atChild := (enrichedNestedHosts M bottom n hl.le (q.1 v.1)).site v.2
    exact (M.stepPrivatePrograms_birth rows number hl c old q.2 v.1 atChild).trans (ih hl.le (q.1 v.1) v.2)

variable (q : (packHistory bottom M.epoch T).Index)

/-- The retained bank at the row-major original leaf address has exactly its original
birth tape and observation fiber, through every intervening subdivision and histogram. -/
theorem terminalPrivatePrograms_birth (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :
    (M.terminalPrivatePrograms rows number bottom base q ((enrichedOuterHosts M bottom q).site ⟨i,v⟩)).birth =
      (base v).birth := by
  let orig := originalNames (k := fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
  let u := orig.symm ⟨i,v⟩
  have hb := M.historyPrivatePrograms_birth rows number bottom base T le_rfl q u
  exact hb.trans (congrArg (fun x : (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout.Site =>
    (base x.2).birth) (orig.apply_symm_apply ⟨i,v⟩))

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryCompilerRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

/-- Each private lineage exposes precisely the executable retained or born
site installed at its true host by the crossing stage. -/
theorem privatePrograms_program (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seedName position siteID edgeID portID
        (fun u => (old u.1 u.2).program)
        (fun u => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot) portID
          u e s.label s.perm seedName s.orient (0,false) q edgeID) v := by
  rcases v with oldV | fresh <;> rfl

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryLeafPrograms
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {I P K : Type} [Fintype I] [Fintype P] {bits : P → ℕ} {A : ℕ → Type*} {depth : ℕ → ℕ}
  (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Restricting the actual nested presentation returns the programs of the
corresponding flat child block, including the original per-copy ordering. -/
theorem subInitial_nested (n : ℕ) (flat : Fin (k^(n+1)) → A 0)
    (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout) (j : Fin k) :
    subInitial (view := view) n (leavesEquiv k _ (n+1) flat)
      (nestedPrivatePrograms (fun x => (view 0 x).pack) (n+1) flat initial) j =
      nestedPrivatePrograms (fun x => (view 0 x).pack) n (fun i => flat (copyIndex k n (j,i)))
        (fun i => initial (copyIndex k n (j,i))) := by
  funext v
  rfl

set_option maxHeartbeats 1200000 in
/-- Genuine field or resource properties at each original flat input imply
the corresponding base hypotheses on the nested replay. -/
theorem nestedLeaves_within (good : ∀ n (x : A n), Site.Programs (view n x).pack.layout → Prop)
    (n : ℕ) (flat : Fin (k^n) → A 0) (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (hb : ∀ z, good 0 (flat z) (initial z)) :
    LeavesWithin (view := view) good n (leavesEquiv k _ n flat)
      (nestedPrivatePrograms (fun x => (view 0 x).pack) n flat initial) := by
  induction n with
  | zero =>
    dsimp only [LeavesWithin,nestedPrivatePrograms]
    change good 0 (flat 0) _
    refine (congrArg (good 0 (flat 0)) ?_).mpr (hb 0)
    funext v
    rfl
  | succ n ih =>
    intro j
    let sub := fun i => flat (copyIndex k n (j,i))
    let init := fun i => initial (copyIndex k n (j,i))
    change LeavesWithin (view := view) good n (leavesEquiv k _ n sub)
      (subInitial (view := view) n _ (nestedPrivatePrograms _ (n+1) flat initial) j)
    rw [subInitial_nested]
    exact ih sub init (fun i => hb (copyIndex k n (j,i)))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

section Frame

variable {Move X Y Z : Type} [Fintype Move] [Fintype X] [Fintype Y] [Fintype Z] {q w a b : ℕ} {outer inner : Shape}
    (hlev : a=b) (hshape : outer=inner)
    (f : Frame Y (Z ⊕ RouteRows.Pins Move q (a+1) inner.sites inner.edges w))

end Frame

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t V E w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    {A : ℕ → Type u} {view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) A}
    {F : S.EnrichedProgram (offset S start t) view}
    {Data : Type} [Fintype Data]
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (flat : Fin (fan S) → A 0) (words : A S.rounds → Terminal.Input Data V E w → Bool)

private theorem returnedRows_site {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} {p : Pack D P bits K}
    {inner outer : Shape} (hshape : outer = inner) (row : Rows inner p.layout) (v : p.layout.Site) :
    ((returnedRows (p := p) hshape row).site v).val = (row.site v).val := by
  subst outer
  rfl

section Attachment

variable {deep ht c flat words} {post} {dir} {hshape}

/-- The returned site number of each flat external port is the terminal state's stored
site number for the corresponding nested port. -/
theorem Returned.rows_attach (R : Returned (F := F) deep ht c flat words post dir hshape)
    (q : F.Hist R.run.flat) (z : Fin (fan S) × Port (fan S) P t) :
    ((R.rows q).site ((flattenPack S.rounds (F.terminal R.run.flat q).pack).layout.attach z)).val =
      ((dir (R.run.root q)).sites ((F.terminal R.run.flat q).pack.layout.attach
        ((portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm z))).val := by
  rw [R.rows_eq q]
  exact returnedRows_site (p := flattenPack S.rounds (F.terminal R.run.flat q).pack) hshape
    (Terminal.boundaryRows (dir (R.run.root q))).flatten _

end Attachment

variable {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level (offset S start t) S.rounds+1) → Data}

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBoxRosterSupport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicCapacity CellSparse
open Diagonal.ExternalSew.RowTrace
open scoped Classical

/-- Distinct results of the extended subdivision array come from a changed
original entry at exactly the same numeric address. -/
theorem subdivided_difference {s : Shape} {α : Type*} (extra : ℕ) (a b : Fin s.sites → List α)
    (i : Fin (s.subdivide extra).sites) (h : subdivided extra a i ≠ subdivided extra b i) :
    ∃ v, i.val = v.val ∧ a v ≠ b v := by
  by_cases hi : i.val < s.sites
  · exact ⟨⟨i.val,hi⟩,rfl,by simpa [subdivided,hi] using h⟩
  · simp [subdivided,hi] at h

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)
variable {k rounds : ℕ} {V : ℕ → ℕ} (seeds : Fin rounds → ℕ)
    (rect : ∀ j : Fin rounds, V (j.val+1) = siteCapacity e (k*V j.val) (seeds j))
    (a b : Fin (V 0) → List (List Factor))

/-- Distinct bodies in the two complete inner rosters identify a genuine
changed input slot and its actual public row-major bundle address. -/
theorem steps_difference (j : ℕ) (hj : j ≤ rounds) (r : Fin (V j))
    (h : steps e number seeds rect a j r ≠ steps e number seeds rect b j r) :
    ∃ (u : Fin (k^j)) (v : Fin (V 0)),
      r.val = flatOffset (fun l (z : Fin k) => z.val*V l) j u + v.val ∧ a v ≠ b v := by
  induction j with
  | zero => exact ⟨0,r,by simp [flatOffset],h⟩
  | succ j ih =>
    have lt : j < rounds := Nat.lt_of_succ_le hj
    let idx : Fin rounds := ⟨j,lt⟩
    let cast := finCongr (rect idx)
    obtain ⟨r',rr⟩ := cast.symm.surjective r
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective r'
    subst r
    rcases z with z | z
    · obtain ⟨⟨child,row⟩,rfl⟩ := finProdFinEquiv.surjective z
      have diff : steps e number seeds rect a j row ≠ steps e number seeds rect b j row := by
        simpa only [steps,dite_eq_left lt,cast,finCongr_symm,finCongr_apply,Fin.cast_cast,Fin.cast_refl,id_eq,sewn,parallel,Equiv.symm_apply_apply]
          using h
      obtain ⟨u,v,hr,hv⟩ := ih (Nat.le_of_succ_le hj) row diff
      refine ⟨copyIndex k j (child,u),v,?_,hv⟩
      rw [flatOffset_succ]
      change row.val+V j*child.val = child.val*V j + flatOffset _ j u + v.val
      rw [hr,Nat.mul_comm (V j) child.val]
      omega
    · have same : steps e number seeds rect a (j+1) (cast.symm (finSumFinEquiv (.inr z))) =
          steps e number seeds rect b (j+1) (cast.symm (finSumFinEquiv (.inr z))) := by
        simp only [steps,dite_eq_left lt,cast,finCongr_symm,finCongr_apply,Fin.cast_cast,Fin.cast_refl,id_eq,sewn,Equiv.symm_apply_apply]
      exact (h same).elim

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedSubdivision
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Cover.AddressCircuit Shortening Packing Catalog Adaptive
open Shortening.PublicCapacity Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}

private theorem attachRow_heq {D V E V' E' a b : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) a} {p' : PlacedPack D P bits K (Cube D) b}
    {dir : Directory p V E} {dir' : Directory p' V' E'}
    (hl : a=b) (hv : V=V') (he : E=E') (hp : HEq p p') (hd : HEq dir dir') (z : P) :
    (dir.sites (p.pack.layout.attach z)).val = (dir'.sites (p'.pack.layout.attach z)).val := by
  cases hl; cases hv; cases he
  cases eq_of_heq hp
  cases eq_of_heq hd
  rfl

/-- An attached port keeps the exact public site number of its original outer child. -/
theorem Inputs.originalSiteRow {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {w : ℕ} {pre} {c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits)
      (shape := shape) (w := w) budget) t} (input : Inputs deep ht budget V E cap w pre c)
    (i : Fin (fan S)) (p : Port (fan S) P t) :
    ((input.flat i).val.names.sites ((input.flat i).val.placed.pack.layout.attach p)).val =
      ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val := by
  let lev := S.start_level (offset S start t)
  have original := RouteRows.actual_initial S.radius_pos (input.flat i).val.placed (input.initialSites i)
    (c i).val.pack (routes deep ht c i) lev (input.originalPack i) (input.originalRoutes i)
  exact attachRow_heq lev input.siteWidth input.edgeWidth original (input.names i) p

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath

open Crossing Cover Cover.Frame Epoch Epoch.Round Shortening Shortening.Adaptive Packing Physical
open Shortening.PublicRelative Shortening.PreparedBins Shortening.PublicParallel Shortening.StaticRows NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v
variable {D m b k : ℕ} [NeZero D] {K : Type u} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} (p : SourcePath b e h H ν) (last high : ℕ)
    (V E : ℕ → ℕ) (w : ℕ) (cap : ℕ → ℕ) {Extra : ℕ → Type v}
    (keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop) (hk : 0<k)

variable {p last high V E w cap keep hk} in
/-- The actual source order numbers both output rectangles throughout all accepted branches. -/
theorem NamedRun.fixed_directory_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
        (∀ v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val) ∧
        ∀ z, ((r.directory i c hist).cables z).val = (r.program.stage i c).cableNumber e seed.toEmbedding hist z :=
  ⟨r.seedCount i,r.seedCode i,r.numbered i⟩

variable {p last high V E w cap keep hk} in
/-- The fixed site ordering of all physical branch successors. -/
theorem NamedRun.fixed_site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist v,
        ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨n,seed,names⟩ := r.fixed_directory_numbers i
  exact ⟨n,seed,fun c hist => (names c hist).1⟩

variable {p last high V E w cap keep hk} in
/-- Specialize the one fixed stage-wide seed ordering to the chosen child words. -/
theorem NamedRun.site_numbers {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) :
    ∃ seeds : ℕ, ∃ seed : Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1)) ≃ Fin seeds,
      ∀ hist v, ((r.directory i c hist).sites v).val = (siteRows e (r.program.stage i c).input
        (parallelName fun j => (c j).val.names.sites) seed.toEmbedding v).val := by
  obtain ⟨seeds,seed,hs⟩ := r.fixed_site_numbers i
  exact ⟨seeds,seed,hs c⟩

/-- Each retained old site occupies its original within-copy sparse row. -/
theorem NamedRun.retained_sites {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (v : (raw fun j => (c j).val.placed).layout.Site) :
    ((r.directory i c q).sites (.inl v)).val = ((parallelName fun j => (c j).val.names.sites) v).val := by
  obtain ⟨_,_,names⟩ := r.site_numbers i c
  exact names q (.inl v)

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedNamedRowStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing CellEntries
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Shortening.PublicParallel
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem storedSiteName {D l V E : ℕ} {K P : Type} {bits : P → ℕ}
    (result saved : PlacedPack D P bits K (Cube D) l) (rows : Normalized.Directory result V E)
    (names : Normalized.Directory saved V E) (hs : saved = result.dense rows.cables)
    (hd : HEq names rows.dense) (v : result.pack.layout.Site) :
    let store : Storage result.pack.layout saved.pack.layout := by rw [hs]; exact Storage.dense _ rows.cables
    (names.sites (store.site v)).val = (rows.sites v).val := by
  subst saved
  cases eq_of_heq hd
  rfl

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {source : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ t, source.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, source.Node last high V E w k i}
variable (r : source.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (source.NamedGood last high V E w cap keep) i.val)
    (hist : (r.program.stage i c).Index e)

set_option maxHeartbeats 1200000 in
/-- The saved physical row of an arbitrary retained original vertex, including
private boxes with no live attached port. -/
theorem namedSuccessor_site (j : Fin k) (v : (c j).val.placed.pack.layout.Site) :
    let a := r.program.advance i c hist
    let s := (normalizedStage e (r.program.stage i c) hist).trans
      (Retains.store (namesStorage r.program r.saveNames i c hist))
    (a.val.names.sites (s.site ⟨j,v⟩)).val = j.val * V i.val + ((c j).val.names.sites v).val := by
  let step := r.program.stage i c
  let a := r.program.advance i c hist
  calc
    _ = ((r.directory i c hist).sites (.inl ⟨j,v⟩)).val :=
      storedSiteName (step.result e hist) a.val.placed (r.directory i c hist) a.val.names
        (r.stored i c hist) (r.saved_names i c hist) (.inl ⟨j,v⟩)
    _ = _ := (SourcePath.NamedRun.retained_sites source last high V E w cap keep hk r i c hist ⟨j,v⟩).trans (by
      change ((c j).val.names.sites v).val + V i.val*j.val = _
      ac_rfl)

/-- Row-major child offset of the host of each original external port on the
same histogram and the same named state saved by the actual step. -/
theorem namedSuccessor_row (j : Fin k) (p : Port k P i.val) :
    let a := r.program.advance i c hist
    (a.val.names.sites (a.val.placed.pack.layout.attach (j,p))).val =
      j.val * V i.val + ((c j).val.names.sites ((c j).val.placed.pack.layout.attach p)).val := by
  let s := (normalizedStage e (r.program.stage i c) hist).trans (Retains.store (namesStorage r.program r.saveNames i c hist))
  exact (congrArg (fun v => ((r.program.advance i c hist).val.names.sites v).val) (s.attach (j,p))).trans
    (namedSuccessor_site r i c hist j _)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedCompilationRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover Epoch Epoch.Round Shortening Adaptive Packing Shortening.PublicCapacity
open PackedHistoryCircuit PackedHistoryCircuit.Normalized EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m start T t : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {V E cap budget : ℕ → ℕ} {w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ j : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn j}
    (A : Boundary.Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := shape) (w := w) budget) t)

set_option maxHeartbeats 1800000 in
/-- Reading the host row from the actual post-frame directory gives the
incoming child's row plus its static offsets through the inner rectangles.
The digits and rectangle sizes are independent of the chosen histogram. -/
theorem compiledEpoch_row (q : A.program.program.Hist ((A.returned c).run.flat))
    (i : Fin (fan S)) (p : Port (fan S) P t) :
    ((A.epoch.term c q).val.rows.site ((A.epoch.term c q).val.pack.layout.attach (i,p))).val =
      flatOffset (fun j (a : Fin S.fanIn) => a.val*V j) S.rounds i +
        ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val := by
  let returned := A.returned c
  let F := A.program.program
  let stride := fun j (a : Fin S.fanIn) => a.val*V j
  let read (j : ℕ) (a : Boundary.Inner S start t V E cap w P bits j) (p : Port S.fanIn (Port (fan S) P t) j) :=
    (a.val.names.sites (a.val.placed.pack.layout.attach p)).val
  have advance (j : ℕ) (hj : j < S.rounds) (child : Fin S.fanIn → Boundary.Inner S start t V E cap w P bits j)
      (hist : (F.system.choose j hj child).Index) (a : Fin S.fanIn) (port : Port S.fanIn (Port (fan S) P t) j) :
      read (j+1) ((F.system.choose j hj child).term hist) (a,port) = stride j a + read j (child a) port :=
    namedSuccessor_row A.program ⟨j,hj⟩ child hist a port
  have inside := assignedRows_flat F.system stride read advance S.rounds le_rfl returned.run.flat q (i,p)
  have leaf : read 0 (returned.run.flat i) p = ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val :=
    (congrArg (fun a => read 0 (a i) p) returned.leaves).trans ((A.input c).originalSiteRow i p)
  exact (returned.rows_attach q (i,p)).trans (inside.trans (congrArg (flatOffset stride S.rounds i + ·) leaf))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Epoch Epoch.Round Shortening.StaticRows Shortening.PublicParallel Cover
open PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (i : Fin b)

local notation3 (prettyPrint := false) "Seeds" => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))

/-- Both returned directories use this one code for every physical branch. -/
theorem directorySeed_spec (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) :
    (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
      (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding v).val) ∧
    ∀ z, ((r.directory i c q).cables z).val =
      (r.program.stage i c).cableNumber e (r.directorySeed i).toEmbedding q z :=
  by
    have castSpec {n : ℕ} (code : Seeds ≃ Fin n) (hn : n = Fintype.card Seeds)
        (old : (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) code.toEmbedding v).val) ∧
          ∀ z, ((r.directory i c q).cables z).val = (r.program.stage i c).cableNumber e code.toEmbedding q z) :
        (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) (code.trans (finCongr hn)).toEmbedding v).val) ∧
          ∀ z, ((r.directory i c q).cables z).val =
            (r.program.stage i c).cableNumber e (code.trans (finCongr hn)).toEmbedding q z := by
      subst n
      exact old
    exact castSpec (r.seedCode i) (seedCard r i) (r.numbered i c q)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCompiledInputBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Shortening.PublicCapacity CellSparse
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem subdivision_at_names_C350 {D d j V E np : ℕ} {P K : Type} [Field K]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (known : Fin s.sites → List (List Factor))
    (hprev : BoxRoster.Realizes row.site (fun v => (old v).program.boxes) known) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    BoxRoster.Realizes dir.sites (fun v => (actual v).program.boxes)
      (BoxRoster.subdivided ⌈L/δ⌉₊ known ∘ finCongr hv) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  exact @BoxRoster.subdividePrivatePrograms_roster D np P outFin bits p.layout s row (r.routes δ)
    ⌈L/δ⌉₊ (Rows.route_interior_le r δ) port (changePrivateInstance p.layout old) known hprev

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- At the actual named input the child's padded roster is extended with empty
relay slots and reindexed by the input frame's recorded site capacity. -/
theorem installedBoxRoster (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (known : Fin (shape t).sites → List (List Factor))
    (hprev : BoxRoster.Realizes (c i).val.rows.site (fun v => (old i v).program.boxes) known) :
    BoxRoster.Realizes (((A.epoch.run c).flat i).val.names.sites)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program.boxes)
      (BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth) := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact subdivision_at_names_C350 (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir (A.input c).siteWidth
    (A.input c).edgeWidth names (old i) (rows.ports 0) known hprev

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel Epoch Epoch.Round
open Cover Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private theorem savedRoster {D d ns ne : ℕ} {K P : Type}
    {fin fin' : Fintype P} {bits : P → ℕ} (p saved : PlacedPack D P bits K (Cube D) d)
    (dir : Directory p ns ne) (dst : Directory saved ns ne) (stored : saved = p.dense dir.cables)
    (ids : HEq dst dir.dense) (old : @Site.Programs D P fin bits p.pack.layout)
    (known : Fin ns → List (List Factor))
    (h : Realizes dir.sites (fun v => (old v).program.boxes) known) :
    Realizes dst.sites (fun v => (carryPrivatePrograms p saved dir.cables stored (fin := fin) (fin' := fin') old v).program.boxes) known := by
  subst saved
  obtain rfl := eq_of_heq ids
  exact h

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 (prettyPrint := false) "States" => NamedState.Admissible (src.NamedGood last high V E w cap keep)

variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Exact all-slot table roster after the actual named program's second
stable save, under its attained histogram. -/
theorem savePrivatePrograms_roster (i : Fin b) (c : Fin k → States i.val) (q : (r.program.stage i c).Index e)
    (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    (good : ∀ j, Realizes (c j).val.names.sites (fun v => (old j v).program.boxes) (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base i.val)) :
    Realizes (r.program.advance i c q).val.names.sites
      (fun v => (r.program.savePrivatePrograms r.saveNames rows number i c q old v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base (i.val+1)) := by
  let st := r.program.stage i c
  let srcID := parallelName (fun j => (c j).val.names.sites)
  let dir := r.directory i c q
  let slots := siteRows e st.input srcID (r.directorySeed i).toEmbedding
  let pr := st.privatePrograms e q old (rows.sites i c q) dir.cables (rows.ports (i.val+1)) (rows.seeds i) number
  let cuts := fun v => Layer.orderedCuts st.input (CutCircuit.denseRows (raw (fun j => (c j).val.placed)).layout st.slot)
    (rows.ports (i.val+1)) v e st.label st.perm (rows.seeds i) st.orient (0,false) q dir.cables
  let known := BoxRoster.parallel (k := k) fun _ => boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base i.val
  have hold : Realizes srcID (fun v => (old v.1 v.2).program.boxes) known := Realizes.parallel good
  have ha := sewn_realizes e number st.input st.label st.perm st.orient (0,false) q (rows.seeds i)
    srcID (r.directorySeed i) (rows.sites i c q) dir.cables (rows.ports (i.val+1))
    (fun v => (old v.1 v.2).program) cuts known hold
  have he (v) : (pr v).program = roundSites e st.input st.label st.perm st.orient (0,false) q
      (rows.seeds i) number (rows.sites i c q) dir.cables (rows.ports (i.val+1))
      (fun v => (old v.1 v.2).program) cuts v :=
    st.privatePrograms_program e q old _ _ _ _ _ v
  have ht : Realizes slots (fun v => (pr v).program.boxes) (BoxRoster.sewn e number known) := by
    simpa only [he] using ha
  have hn := ht.reindex dir.sites (finCongr (rect i)) (fun v => Fin.ext ((r.directorySeed_spec i c q).1 v))
  have hs := savedRoster (fin' := portFintype) (st.result e q) (r.program.advance i c q).val.placed dir
    (r.program.advance i c q).val.names (r.stored i c q) (r.saved_names i c q) pr _ hn
  simp only [boxRoster,BoxRoster.steps,dite_eq_left i.isLt]
  convert! hs using 2

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedOuterBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1400000
universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (known : ∀ n, Fin (shape n).sites → List (List CellSparse.Factor))

/-- Carry the branch-independent physical site roster through the true outer profile
index and its returned directory, preserving both occupied rows and holes. -/
theorem stepPrivatePrograms_roster {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (step : ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
      (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (q : (M.epoch n c).Index) :
    BoxRoster.Realizes ((M.epoch n c).term q).val.rows.site
      (fun v => (M.stepPrivatePrograms rows number hn c old q v).program.boxes) (known (n+1)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z=y) (f : family y)
      (h : ∀ j : y.Index, BoxRoster.Realizes (y.term j).val.rows.site (fun v => (f j v).program.boxes) (known (n+1))) :
      ∀ j : z.Index, BoxRoster.Realizes (z.term j).val.rows.site
        (fun v => ((Eq.mpr (congrArg family he) f) j v).program.boxes) (known (n+1)) := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number) step q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- A roster chosen independently of the outer histogram is realized at every actual
stored row, following the incoming child tuple of that very profile. -/
theorem historyPrivatePrograms_roster
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) (known 0))
    (step : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ j, Site.Programs (c j).val.pack.layout),
      (∀ j, BoxRoster.Realizes (c j).val.rows.site (fun v => (old j v).program.boxes) (known n)) →
      ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
        (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    BoxRoster.Realizes ((packHistory bottom M.epoch n).term q).val.rows.site
      (fun v => (M.historyPrivatePrograms rows number bottom base n hn q v).program.boxes) (known n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let c := fun j : Fin (fan S) => (packHistory bottom M.epoch n).term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    exact M.stepPrivatePrograms_roster rows number known hl c old (step n hl c old (fun j => ih hl.le (q.1 j))) q.2

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedOriginalBoxResolution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited

/-- Resolving the original transmission at each retained site and keeping the public
table elsewhere gives the exact padded site array, including empty slots. -/
theorem originalBoxes_resolved {X : Type} {s n : ℕ} (old : Fin n ↪ X) (siteID : X ↪ Fin s)
    (known full : Fin s → List (List Factor)) (body : X → List (List Factor))
    (fs : Fin n → List Factor) (realizes : BoxRoster.Realizes siteID body full)
    (outside : ∀ i, i ∉ Set.range (old.trans siteID) → known i = full i)
    (singleton : ∀ j, body (old j) = [fs j]) (i : Fin s) :
    (originalBoxes (old.trans siteID) known i).map (Source.factors fs) =
      FinalCell.slots siteID body i := by
  rw [realizes.slots_eq]
  cases hi : Function.partialInv (old.trans siteID) i with
  | none =>
    have absent : i ∉ Set.range (old.trans siteID) := by
      rintro ⟨j,rfl⟩
      rw [Function.partialInv_left (old.trans siteID).injective] at hi
      contradiction
    rw [originalBoxes,hi,Option.elim_none,List.map_map]
    change (known i).map id = full i
    simpa only [List.map_id_fun,id_eq] using outside i absent
  | some j =>
    obtain rfl := ((old.trans siteID).injective.isPartialInv j i).mp hi
    rw [originalBoxes_at,show (old.trans siteID) j = siteID (old j) from rfl,realizes.live,singleton]
    rfl

end CellPacketGeometry.History

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellSparse Packet CellPacketGeometry.History Inherited
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)
    (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ) (bottom : Admissible good 0)
    (base : Site.Programs bottom.val.pack.layout) (q : (packHistory bottom M.epoch T).Index)
    (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)

local notation3 (prettyPrint := false) "leaf(" j ")" => descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j
local notation "old" => originalDescriptionRows M bottom q dir count order
local notation3 (prettyPrint := false) "siteID" => ((packHistory bottom M.epoch T).term q).val.rows.site
local notation "program" => M.terminalPrivatePrograms rows number bottom base q

/-- A terminal site's original transmission row contains exactly the one-copy
factor tables of the corresponding bottom program. -/
theorem originalDescription_boxes (j : Fin dir.entries) :
    ((program) ((old) j)).program.boxes = (base (leaf(j)).2).program.boxes := by
  rw [Site.Lineage.boxes_eq_birth,Site.Lineage.boxes_eq_birth]
  exact congrArg Site.boxes (M.terminalPrivatePrograms_birth rows number bottom base q (leaf(j)).1 (leaf(j)).2)

/-- In a selected outer history the opaque entries resolve to their original bottom
boxes. The remaining physical rows contain the public factor tables of that history. -/
theorem originalDescription_resolved
    (known full : Fin (shape T).sites → List (List Factor)) (fs : Fin dir.entries → List Factor)
    (realizes : BoxRoster.Realizes (siteID) (fun v => ((program) v).program.boxes) full)
    (outside : ∀ i, i ∉ Set.range ((old).trans (siteID)) → known i = full i)
    (single : ∀ j, (base (leaf(j)).2).program.boxes = [fs j]) (i : Fin (shape T).sites) :
    (originalBoxes ((old).trans (siteID)) known i).map (Source.factors fs) =
      FinalCell.slots (siteID) (fun v => ((program) v).program.boxes) i :=
  originalBoxes_resolved (old) (siteID) known full _ fs realizes outside
    (fun j => (originalDescription_boxes M rows number bottom base q dir count order j).trans (single j)) i

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedBoxReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Epoch Epoch.Round Cover
open Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)
local notation3 (prettyPrint := false) "States" => NamedState.Admissible (src.NamedGood last high V E w cap keep)
variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val)
    (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Every attained original histogram has the same public slot array, with
the actual original factors in the repeated input rows and all holes preserved. -/
theorem replayPrivatePrograms_roster (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → States 0)
    (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : (r.program.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    let state := RowTrace.state r.program.system n hn (leavesEquiv k _ n flat) q
    let input := nestedPrivatePrograms (fun a : States 0 => a.val.placed.pack) n flat initial
    Realizes state.val.names.sites
      (fun v => (r.program.replayPrivatePrograms r.saveNames rows number n hn (leavesEquiv k _ n flat) input q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n) := by
  intro state input
  let valid := fun (n : ℕ) (x : States n) (pr : Site.Programs x.val.placed.pack.layout) =>
    Realizes x.val.names.sites (fun v => (pr v).program.boxes) (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n)
  have start : Program.LeavesWithin (view := fun _ (a : States _) => a.val.placed) valid n (leavesEquiv k _ n flat) input :=
    Program.nestedLeaves_within (fun _ (a : States _) => a.val.placed) valid n flat initial leaf
  exact r.program.replayPrivatePrograms_invariant r.saveNames rows number valid
    (fun i c q old h => r.savePrivatePrograms_roster rows number rect base i c q old h) n hn _ input start q

/-- The actual terminal flatten keeps every prescribed public row at its native
site index, including unused slots and original private table references. -/
theorem flatPrivatePrograms_roster (flat : Fin (k^b) → States 0) (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : r.program.Hist flat) :
    let state := RowTrace.state r.program.system b le_rfl (leavesEquiv k _ b flat) q
    Realizes state.val.names.sites
      (fun v => (r.program.flatPrivatePrograms r.saveNames rows number flat initial q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base b) := by
  intro state
  exact r.replayPrivatePrograms_roster rows number rect base b le_rfl flat initial leaf q

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.StaticRows Packing Packing.Inherited CellSparse
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem returnedRoster {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout)
    {body : p.layout.Site → List (List Factor)} {known : Fin s.sites → List (List Factor)}
    (h : BoxRoster.Realizes rows.site body known) :
    BoxRoster.Realizes (returnedRows (p := p) hs rows).site body (known ∘ finCongr (congrArg Shape.sites hs)) := by
  subst s'
  exact h

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "d" => offset S start t
local notation "counts" => SourcePath.NamedRun.rosterSeeds S.source S.last (S.high d)

/-- Every actual histogram of the compiled outer epoch returns the same public
roster when all children realize the given padded input roster. -/
theorem epochBoxRoster (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (rect : ∀ i : Fin S.rounds, V (i.val+1) = siteCapacity e (S.fanIn*V i.val) (counts i))
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (known : Fin (shape t).sites → List (List Factor))
    (hprev : ∀ i, BoxRoster.Realizes (c i).val.rows.site (fun v => (old i v).program.boxes) known)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) :
    BoxRoster.Realizes (A.epoch.term c q).val.rows.site
      (fun v => (A.epoch.privatePrograms rows c old number q v).program.boxes)
      (SourcePath.NamedRun.boxRoster (src := S.source) (last := S.last) (high := S.high d)
        (k := S.fanIn) (V := V) number rect
        (BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth) S.rounds
        ∘ finCongr (congrArg Shape.sites endShape)) := by
  let flat := (A.epoch.run c).flat
  let initial := A.epoch.installedPrivatePrograms rows c old
  let input := BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth
  have leaf := fun i => A.installedBoxRoster rows c old i known (hprev i)
  have root := A.program.flatPrivatePrograms_roster rows number rect input flat initial leaf q
  let p := flattenPack S.rounds (A.epoch.F.terminal flat q).pack
  let dir := ((A.returned c).run.root q).val.names
  let nativeRows : Rows ⟨V S.rounds,E S.rounds⟩ p.layout := (Terminal.boundaryRows dir).flatten
  change BoxRoster.Realizes ((A.returned c).rows q).site _ _
  rw [(A.returned c).rows_eq q]
  exact returnedRoster p endShape nativeRows root

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedHistoryBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited PublicCapacity EnrichedOuter CellSparse Diagonal.ExternalSew
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (start : ℕ) (number : e.Entry → ℕ)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))

omit [NeZero D] in
private theorem steps_congr {b k : ℕ} {V : ℕ → ℕ} {n₁ n₂ : Fin b → ℕ} (h : n₁ = n₂)
    (r₁ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₁ i))
    (r₂ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₂ i))
    (base : Fin (V 0) → List (List Factor)) :
    BoxRoster.steps e number n₁ r₁ base = BoxRoster.steps e number n₂ r₂ base := by
  subst n₂
  rfl

variable {S start} {P : Type} [Fintype P] {bits : P → ℕ} {T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

/-- Every attained history realizes the same scheduled table roster as the initial
tables propagate through the actual private programs and returned site directories. -/
theorem Compiled.historyBoxRoster (C : Compiled bits deep budget cap w)
    (rows : ∀ n hn, (C.machine n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) initialRoster)
    (t : ℕ) (ht : t ≤ T) (q : (packHistory bottom C.machine.epoch t).Index) :
    BoxRoster.Realizes ((packHistory bottom C.machine.epoch t).term q).val.rows.site
      (fun v => (C.machine.historyPrivatePrograms rows number bottom base t ht q v).program.boxes)
      (historyRoster S start number initialRoster t) := by
  refine C.machine.historyPrivatePrograms_roster rows number (historyRoster S start number initialRoster)
    bottom base initial ?_ t ht q
  intro n hn c old previous z
  let oldRoster := historyRoster S start number initialRoster n
  let extended := BoxRoster.subdivided (s := boundaryShape S start n) (interiors S) oldRoster
  let native := SourcePath.NamedRun.rosterSeeds S.source S.last (S.high (offset S start n))
  have counts : native = fun i => seedCount S start n i.val := funext (stageSeeds_offset S deep hn)
  have rect (i : Fin S.rounds) : (before S start n (i.val+1)).sites =
      StaticRows.siteCapacity e (S.fanIn*(before S start n i.val).sites) (native i) := by
    rw [congrFun counts i]
    rfl
  have step := (C.atLevel n hn).epochBoxRoster (rows n hn) number rect c old oldRoster previous z
  have agree := steps_congr (k := S.fanIn) (V := fun j => (before S start n j).sites)
    number counts rect (fun _ => rfl) extended
  change BoxRoster.Realizes _ _ (BoxRoster.steps (k := S.fanIn) (V := fun j => (before S start n j).sites)
    e number (fun i : Fin S.rounds => seedCount S start n i.val) (fun _ => rfl) extended S.rounds)
  rw [← agree]
  exact step

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open Shortening.PublicCapacity Shortening.Adaptive
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge) (d : ℕ)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "B" => SelectedSchedule.boundary S (d+1)

local notation "O" => Pins S (d+1) B w

private theorem rowNumbers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout) :
    (∀ v, ((returnedRows (p := p) hs rows).site v).val = (rows.site v).val) ∧
    (∀ a, ((returnedRows (p := p) hs rows).edge a).val = (rows.edge a).val) := by
  subst s'; exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- The row of an exterior block is its original tile ordinal. The cable row is the
row-major pair of its source tile ordinal and its physical Cayley direction. -/
theorem seedState_rows (table : (N).Tables K) (words : O 0 → Bool) :
    let a := seedState S G d order position copies table words
    (∀ i, (a.rows.site (a.pack.layout.attach i)).val = i.val) ∧
    (∀ z : (N).Edge, (a.rows.edge z).val =
      (finProdFinEquiv (order.symm z.1,Fintype.equivFin (Direction axes) z.2)).val) := by
  intro a
  have ids := rowNumbers (Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  refine ⟨fun i => (ids.1 (order i)).trans ?_,ids.2⟩
  exact congrArg Fin.val (order.symm_apply_apply i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEnrichedOriginalRowOuter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
variable {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w : ℕ} (C : SelectedSchedule.Compiled bits deep budget cap w)

local notation "Admit" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
  (shape := SelectedSchedule.boundaryShape S start) (w := w) budget)

set_option maxHeartbeats 1400000 in
/-- The genuine compiled machine reads the row of an original port at the
sum of its public copy displacements and the row in the selected leaf. -/
theorem compiledFlat_row (n : ℕ) (hn : n ≤ T) (flat : Fin ((fan S)^n) → Admit 0)
    (q : (C.machine.system.histories n hn (leavesEquiv (fan S) _ n flat)).Index)
    (z : Fin ((fan S)^n) × P) :
    let root := state C.machine.system n hn (leavesEquiv (fan S) _ n flat) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 +
        ((flat z.1).val.rows.site ((flat z.1).val.pack.layout.attach z.2)).val := by
  let read (n : ℕ) (s : Admit n) (p : Port (fan S) P n) := (s.val.rows.site (s.val.pack.layout.attach p)).val
  exact assignedRows_flat C.machine.system (compiledOffset S start) read
    (fun t ht c q i p => compiledEpoch_row (C.atLevel t ht) c q i p) n hn flat q z

/-- The physical row at a repeated bottom input, stated directly on the
actual finite system histogram used by the transcript checker. -/
theorem compiledRepeated_row (bottom : Admit 0) (n : ℕ) (hn : n ≤ T) :
    ∀ q : (C.machine.system.histories n hn (repeatLeaf (fan S) bottom n)).Index, ∀ z : Fin ((fan S)^n) × P,
    let root := state C.machine.system n hn (repeatLeaf (fan S) bottom n) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + (bottom.val.rows.site (bottom.val.pack.layout.attach z.2)).val := by
  rw [← OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Machine.flat_repeat bottom n]
  exact compiledFlat_row C n hn (fun _ => bottom)

/-- The same numeric row in the packHistory index used for the physical
tensor and the terminal receiving-site injection. -/
theorem compiledPack_row (bottom : Admit 0) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom C.machine.epoch n).Index)
    (z : Fin ((fan S)^n) × P) :
    let root := (packHistory bottom C.machine.epoch n).term q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + (bottom.val.rows.site (bottom.val.pack.layout.attach z.2)).val := by
  let eqv := outerEquiv (T := T) bottom C.machine.epoch n hn
  have hx := compiledRepeated_row C bottom n hn
  rw [C.machine.system_eq] at hx
  have h := outerEquiv_state bottom C.machine.epoch n hn (eqv.symm q)
  change (packHistory bottom C.machine.epoch n).term (eqv (eqv.symm q)) = _ at h
  rw [eqv.apply_symm_apply] at h
  let read (s : Admit n) := (s.val.rows.site (s.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val
  exact (congrArg read h).trans (hx (eqv.symm q) z)

section Grid

variable {tiles : ℕ} {portWidth : Fin tiles → ℕ}
variable (compiled : SelectedSchedule.Compiled portWidth deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := portWidth)
  (shape := SelectedSchedule.boundaryShape S start) (w := w) budget) 0)
variable (order : ∀ p : Fin tiles, (bottom.val.rows.site (bottom.val.pack.layout.attach p)).val = p.val)
include order

/-- Tile-indexed receiving row on the genuine selected pack history. -/
theorem compiledPack_gridRow (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom compiled.machine.epoch n).Index)
    (z : Fin ((fan S)^n) × Fin tiles) :
    let root := (packHistory bottom compiled.machine.epoch n).term q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) (Fin tiles) n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + z.2.val := by
  exact (compiledPack_row compiled bottom n hn q z).trans (congrArg (_ + ·) (order z.2))

end Grid
end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalDescriptionPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Shortening Shortening.Adaptive Shortening.PublicCapacity Packing
open BorderVNP.Epoch BorderVNP.Epoch.Round Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Normalized EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
    {start T w : ℕ} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (dir : Directory.Layout) {pw : Fin dir.sites → ℕ}
    (compiled : SelectedSchedule.Compiled pw deep budget cap w)
    (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=SelectedSchedule.boundaryShape S start)
      (w:=w) (bits:=pw) budget) 0)
    (count : dir.entries=(fan S)^T*dir.sites) (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)
    (initial : ∀ i, bottom.val.pack.layout.attach i = order i)
    (named : ∀ i, (bottom.val.rows.site (order i)).val = i.val)
    (q : (packHistory bottom compiled.machine.epoch T).Index)

local notation "sh" => SelectedSchedule.boundaryShape S start T
local notation "off" => flatOffset (compiledOffset S start) T

include initial named in
/-- The checked public slot for each original private description equals
the true stable site number of the physical retained-box injection. -/
theorem originalDescription_selector (positive : 0<(sh).sites) (j : Fin dir.entries) :
    let s := ((packHistory bottom compiled.machine.epoch T).term q).val
    let old := originalDescriptionRows compiled.machine bottom q dir count order
    originalPins positive off ((finCongr count) j) = s.rows.site (old j) := by
  intro s old
  let z : Fin ((fan S)^T) × Fin dir.sites := finProdFinEquiv.symm ((finCongr count) j)
  let h := enrichedOuterHosts compiled.machine bottom q
  have id : s.rows.site ((flattenPack T s.pack).layout.attach z) = s.rows.site (old j) :=
    congrArg s.rows.site ((h.attach z).trans (congrArg (fun v => h.site ⟨z.1,v⟩) (initial z.2)))
  have row := compiledPack_gridRow compiled bottom (fun i => (congrArg (fun v => (bottom.val.rows.site v).val) (initial i)).trans (named i))
    T le_rfl q z
  have oi := originalPin_value positive off z _ row.symm
  rw [show finProdFinEquiv z = (finCongr count) j from finProdFinEquiv.apply_symm_apply _] at oi
  exact oi.trans id

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBoxErasure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace Shortening.StaticRows
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m) (S : SiteSchedule e) (start : ℕ)
variable (number : e.Entry → ℕ)

/-- Any changed terminal row has one specific bottom slot and row-major copy
index. Their chronological displacement is the public compiled port offset. -/
theorem historyRoster_difference
    (full erased : Fin (boundaryShape S start 0).sites → List (List Factor))
    (t : ℕ) (r : Fin (boundaryShape S start t).sites)
    (change : historyRoster S start number full t r ≠ historyRoster S start number erased t r) :
    ∃ (child : Fin ((fan S)^t)) (bottom : Fin (boundaryShape S start 0).sites),
      r.val=flatOffset (compiledOffset S start) t child + bottom.val ∧ full bottom≠erased bottom := by
  induction t with
  | zero => exact ⟨0,r,by simp [flatOffset],change⟩
  | succ t ih =>
    let V := fun j => (before S start t j).sites
    let seeds := fun i : Fin S.rounds => seedCount S start t i.val
    let rect := fun i : Fin S.rounds => (rfl : V (i.val+1) = siteCapacity e (S.fanIn*V i.val) (seeds i))
    let fa := BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
      (historyRoster S start number full t)
    let fb := BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
      (historyRoster S start number erased t)
    have diff : BoxRoster.steps e number seeds rect fa S.rounds r ≠ BoxRoster.steps e number seeds rect fb S.rounds r := change
    obtain ⟨inner,subrow,atInner,changed⟩ :=
      BoxRoster.steps_difference e number seeds rect fa fb S.rounds le_rfl r diff
    obtain ⟨prev,subval,hdiff⟩ := BoxRoster.subdivided_difference (interiors S)
      (historyRoster S start number full t) (historyRoster S start number erased t) subrow changed
    obtain ⟨old,first,atOld,baseChange⟩ := ih prev hdiff
    refine ⟨copyIndex (fan S) t (inner,old),first,?_,baseChange⟩
    rw [flatOffset_succ,atInner,subval,atOld,Nat.add_assoc]
    rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.EnrichedOuter RowTrace
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable {start T w : ℕ} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
variable (dir : Directory.Layout) {pw : Fin dir.sites → ℕ}
variable (compiled : SelectedSchedule.Compiled pw deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=SelectedSchedule.boundaryShape S start)
  (w:=w) (bits:=pw) budget) 0)
variable (count : dir.entries=(fan S)^T*dir.sites) (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)
variable (initial : ∀ i, bottom.val.pack.layout.attach i=order i)
variable (named : ∀ i, (bottom.val.rows.site (order i)).val=i.val)
variable (q : (packHistory bottom compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "rootState" => ((packHistory bottom compiled.machine.epoch T).term q).val
local notation3 (prettyPrint := false) "entry₀" => (originalDescriptionRows compiled.machine bottom q dir count order).trans (rootState).rows.site

include initial named in
/-- The branch-independent roster with all bottom factor bodies erased agrees
with the full roster at every site outside the authentic original-entry injection. -/
theorem erasedRoster_outside (number : e.Entry → ℕ)
    (initialRoster : Fin (SelectedSchedule.boundaryShape S start 0).sites → List (List Factor))
    (bodies : bottom.val.pack.layout.Site → List (List Factor))
    (base : BoxRoster.Realizes bottom.val.rows.site bodies initialRoster)
    (r : Fin (SelectedSchedule.boundaryShape S start T).sites) (notOriginal : r ∉ Set.range (entry₀)) :
    SelectedSchedule.historyRoster S start number (fun _ => []) T r =
      SelectedSchedule.historyRoster S start number initialRoster T r := by
  by_contra neq
  obtain ⟨bundle,bottomRow,located,changed⟩ := SelectedSchedule.historyRoster_difference e S start number
    initialRoster (fun _ => []) T r (Ne.symm neq)
  have live : bottomRow ∈ Set.range bottom.val.rows.site := by
    by_contra absent
    exact changed (base.hole bottomRow absent)
  obtain ⟨v,atV⟩ := live
  let tile := order.symm v
  let j := (finCongr count).symm (finProdFinEquiv (bundle,tile))
  have tileVal : bottomRow.val=tile.val := by
    rw [←atV]
    simpa only [tile,Equiv.apply_symm_apply] using named tile
  have address : flatOffset (compiledOffset S start) T bundle+tile.val = r.val := by rw [tileVal] at located; exact located.symm
  have pos : 0<(SelectedSchedule.boundaryShape S start T).sites := Nat.zero_lt_of_lt r.isLt
  have eqn := PackedHistoryCircuit.TerminalCells.originalDescription_selector dir compiled bottom count order
    initial named q pos j
  have read := PackedHistoryCircuit.TerminalCells.originalPin_value pos (flatOffset (compiledOffset S start) T)
    (bundle,tile) r address
  refine notOriginal ⟨j,?_⟩
  change (rootState).rows.site (originalDescriptionRows compiled.machine bottom q dir count order j) = r
  rw [←eqn]
  simpa only [j,Equiv.apply_symm_apply] using read

include initial named in
/-- For every selected branch the static opaque box directory is exactly the
typed schedule identified by its authentic retained-original embedding. -/
theorem scheduledBoxes_eq (number : e.Entry → ℕ) (pos : 0<(SelectedSchedule.boundaryShape S start T).sites) :
    scheduledBoxes dir count number pos = CellPacketGeometry.History.originalBoxes (entry₀)
      (SelectedSchedule.historyRoster S start number (fun _ => []) T) := by
  have key : (fun j : Fin dir.entries => PackedHistoryCircuit.TerminalCells.originalPins pos
      (flatOffset (compiledOffset S start) T) ((finCongr count) j)) = (entry₀) := by
    funext j
    exact PackedHistoryCircuit.TerminalCells.originalDescription_selector dir compiled bottom count order
      initial named q pos j
  funext i
  unfold scheduledBoxes CellPacketGeometry.History.originalBoxes
  rw [key]

include initial named in
/-- Resolution of every original input key and public paid table of the actual
terminal machine, using its bottom realization and single original factor table.
The resulting schedule is fixed before its branch index and private factor values. -/
theorem scheduledBoxes_resolved (rows : ∀ t ht, (compiled.machine t ht).F.SiteRows)
    (number : e.Entry → ℕ) (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)
    (base : Site.Programs bottom.val.pack.layout)
    (initialRoster : Fin (SelectedSchedule.boundaryShape S start 0).sites → List (List Factor))
    (real : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) initialRoster)
    (fs : Fin dir.entries → List Factor)
    (single : ∀ j, (base ((descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j).2)).program.boxes = [fs j])
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    (scheduledBoxes dir count number pos i).map (CellSparse.Packet.Source.factors fs) =
      FinalCell.slots (rootState).rows.site
        (fun v => (compiled.machine.terminalPrivatePrograms rows number bottom base q v).program.boxes) i := by
  rw [scheduledBoxes_eq dir compiled bottom count order initial named q number pos]
  apply originalDescription_resolved compiled.machine rows number bottom base q dir count order _
    (SelectedSchedule.historyRoster S start number initialRoster T) fs _ _ single i
  · exact compiled.historyBoxRoster rows number bottom base initialRoster real T le_rfl q
  · exact erasedRoster_outside dir compiled bottom count order initial named q number initialRoster
      (fun v => (base v).program.boxes) real

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSignedBoxResolution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "original" v => W.seedStored position tag sites edges ports channels groups v

/-- Every scheduled paid entry and every original pointer, including pointers
with the same bytes on different leaves, resolves to its own ordered boxes
on a genuine public history. All unused destination rows resolve to empty. -/
theorem frozen_signed_boxes_resolved
    (rows : ∀ t ht, (plan.compiled.machine t ht).F.SiteRows) (number : e.Entry → ℕ)
    (q : (packHistory leaf plan.compiled.machine.epoch T).Index) (dir : Directory.Layout)
    (room : 0 < (boundaryShape S (d+1) T).sites) (i : Fin (boundaryShape S (d+1) T).sites) :
    let publicDir := { dir with sites := tiles, entries := (fan S)^T * tiles }
    let bodies := fun j : Fin ((fan S)^T * tiles) => original (order (finProdFinEquiv.symm j).2)
    let final := ((packHistory leaf plan.compiled.machine.epoch T).term q).val
    (scheduledBoxes publicDir rfl number room i).map (CellSparse.Packet.Source.factors bodies) =
      FinalCell.slots final.rows.site (fun v => (plan.compiled.machine.terminalPrivatePrograms rows number leaf seed q v).program.boxes) i := by
  intro publicDir bodies final
  let fine := fun v => (seed v).program.boxes
  let initial := FinalCell.slots (leaf).val.rows.site fine
  have real : BoxRoster.Realizes (leaf).val.rows.site fine initial := by
    constructor
    · intro v
      simp only [initial,FinalCell.slots,Function.partialInv_left (leaf).val.rows.site.injective,Option.elim_some]
    · intro i hole
      have none : Function.partialInv (leaf).val.rows.site i = none := by
        cases h : Function.partialInv (leaf).val.rows.site i with
        | none => rfl
        | some v => exact (hole ⟨v,((leaf).val.rows.site.injective.isPartialInv v i).mp h⟩).elim
      simp only [initial,FinalCell.slots,none,Option.elim_none]
  have named : ∀ j, ((leaf).val.rows.site (order j)).val = j.val := fun j =>
    (Boundary.seedState_rows S G d order position copies table geometry).1 j
  exact scheduledBoxes_resolved publicDir plan.compiled leaf rfl order (fun _ => rfl) named q rows number room seed initial real
    bodies (fun _ => rfl) i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan.frozen_signed_boxes_resolved := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan.frozen_signed_boxes_resolved
