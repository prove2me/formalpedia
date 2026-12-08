-- Prove2me | Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
-- name    : BorderChosen433D02
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:43:17.70182+00:00
-- url     : https://prove2.me/theorems/c2b147e8-f2dd-5487-9dfb-23296928d748
-- title:
--   Normalized history compilation and the signed packet
-- statement:
--   The definitions assemble the inherited birth data, parallel order, frozen tape and bottom bank of the normalized history. They also specify the execution and return data for a subdivision, the enriched named program and the charges for a signed packet. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedHistoryNormalizedCompilation.lean

import Definitions.hex_90.hex_7a.Def_BorderChosen433D02C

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
-- OAI.Computability.BorderVNP.DiagonalExternalSewNormalized
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing CellEntries PackedHistoryCircuit.Normalized
open scoped Classical

variable {k D m d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (e : PaidIdentity K D m)

/-- The input sort, cut, and sewn profile keep every old host and port.
The sorted cable order affects which bits are cut but not the attachment
of an external port. -/
noncomputable def normalizedStage (s : Stage m B d' child) (q : s.Index e) :
    Retains (raw child).layout (s.result e q).pack.layout :=
  (Retains.store (Storage.dense (raw child).layout s.slot)).trans
    (⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => rfl⟩ : Retains s.input.layout (s.result e q).pack.layout)

variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view) (save : DenseReplay.Saved F)

noncomputable def savedState (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (q : (F.system.histories n hn a).Index) := (F.system.layer n).state ((F.system.histories n hn a).term q)

/-- Every prior sort and every actual public histogram in the normalized
history contributes its own real vertex address map. -/
noncomputable def normalizedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout (view n (savedState F n hn a q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => savedState F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => normalizedAncestry n hj.le (a j) (q.1 j)).trans
      ((normalizedStage e (F.stage i c) q.2).trans (Retains.store (save i c q.2)))

/-- Flattened original vertex addresses on the actual densely saved
terminal layout of this normalized history. -/
noncomputable def normalizedHosts (a : Fin (k^steps) → A 0)
    (q : (F.system.histories steps le_rfl (leavesEquiv k (A 0) steps a)).Index) :
    Retains (parallelPacks fun i => (view 0 (a i)).pack).layout
      (flattenPack steps (view steps (savedState F steps le_rfl (leavesEquiv k (A 0) steps a) q)).pack).layout :=
  (flatOriginal (fun x => (view 0 x).pack) steps a).trans
    (normalizedAncestry F save steps le_rfl (leavesEquiv k (A 0) steps a) q).flat

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNamedState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Packing Shortening Shortening.Adaptive Epoch Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

namespace NamedState

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {lev V E : ℕ → ℕ} {W : ℕ → Type} {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] [∀ j, Fintype (W j)]
    {w : ℕ → ℕ} (e : PaidIdentity K D m)

variable {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E)
    (W := W) (Extra := Extra) (k := k) (bits := bits) j → Prop}

variable (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val),
    Stage m (B i) (lev (i.val+1)) (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (hist : (stage i c).Index e),
      Directory ((stage i c).result e hist) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))

variable (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

/-- The admissible normalized program that advances the same assigned words as the circuit.
Its sole closure requirement concerns the exact output just computed at this histogram. -/
noncomputable def program : Normalized.Program (B := B) e
    (fun n (x : Admissible good n) => x.val.placed) where
  stage := stage
  advance i c q := ⟨save e stage room kernel names extra i c q,closed i c q⟩
  sound i c q :=
    let s := (stage i c).result e q
    let d := names i c q
    ⟨s.dense_tensor d.cables,s.dense_length d.cables,s.dense_concentration d.cables⟩

/-- Equality to the actual stored pin vector enforces every payload bit,
including the unspecified entries of the sparse mathematical row relation. -/
def represents : Represents (Admissible good) W := fun _ y x => y = x.val.words

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedBirthRaw
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The multiplicity word which allocates the work at a particular fixed seed site. -/
def workCount : TemplateSite e → Option (Fin e.count)
  | .inl _ | .inr (.inl _) => none
  | .inr (.inr ⟨a,_⟩) => some a

/-- Fixed number of work bits per occurrence at a new physical site. -/
noncomputable def workScale : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool)*(Fintype.card (Fin D × Bool)*Nat.clog 2 e.count)
  | .inr (.inl _) => Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count + 2*m)
  | .inr (.inr ⟨a,v⟩) => 2 * PaidBox.arity e a v

/-- Actual immutable site's local work length at the accepted multiplicities. -/
noncomputable def intrinsicWork (j : ℕ) (p : Fin e.count → ℕ) (v : TemplateSite e) : ℕ :=
  workScale e v * (workCount e v).elim j p

/-- Intrinsic work agrees with the whole padded bank at both profile site kinds. -/
theorem work_profile (j : ℕ) (p : Fin e.count → ℕ) (hp : ∑ i,p i = j) (r : Unit ⊕ (Fin D × Bool)) :
    intrinsicWork e j p (profileNode e r) = BankCharges.volume e j p (profileNode e r) := by
  rcases r with ⟨⟩ | t
  · simp only [intrinsicWork,workScale,workCount,profileNode,BankCharges.volume,Option.elim,originStride]
    ac_rfl
  · simp only [intrinsicWork,workScale,workCount,profileNode,BankCharges.volume,Option.elim,terminalStride j m p hp]
    ac_rfl

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C284 := (output e p bin perm positive first q).layout
variable (a : S) {ne np : ℕ} (edgeID : (G_C284 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 (prettyPrint := false) "G₀" => G_C284 e p bin perm positive first q
local notation3 (prettyPrint := false) "j₀" => blocks p.layout bin perm m a

/-- The two possible endpoint starts in the immutable new incidence array. -/
noncomputable def newEnd (z : TemplateEdge e) (src : Bool) : ℕ :=
  let u : (G₀).Edge := .inr (.inr ⟨a,z⟩)
  if src then wireStart G₀ edgeID portID ((G₀).src u) ⟨u,.inl rfl⟩
  else wireStart G₀ edgeID portID ((G₀).dst u) ⟨u,.inr rfl⟩

/-- Complete immutable operands for the shared origin/terminal/paid packet emitters. -/
noncomputable def relativeRaw : Raw e → ℕ
  | .inl i => i.elim j₀ (q a).val
  | .inr ⟨_,none⟩ | .inr ⟨_,some none⟩ => 0
  | .inr ⟨v,some (some r)⟩ => (reference e v r).elim 0 fun u =>
    intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u.1 u.2

/-- A real physical input uses the immutable work prefix and the true stable endpoint start. -/
theorem relative_raw_ref (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (src : Bool)
    (h : reference e v r = some (u,src)) :
    relativeRaw e p bin perm positive first q a edgeID portID (.inr ⟨v,some (some r)⟩) =
      intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u src := by
  simp [relativeRaw,h]

variable {ns : ℕ} (siteID : (G_C284 e p bin perm positive first q).Site ↪ Fin ns)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedBirthAdjust
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening.StaticRows BankJoint ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Intrinsic arithmetic at one pin of the complete shared paid-site directory. -/
noncomputable def adjust : Raw e → WidthExpr (Raw e)
  | .inl i => .field (.inl i)
  | .inr ⟨_,none⟩ | .inr ⟨_,some none⟩ => .const 0
  | .inr ⟨v,some (some b)⟩ =>
    match reference e v b with
    | none => .const 0
    | some _ => .binary .add (PoolCircuit.scaleExpr (.inl (workCount e v)) (workScale e v))
        (.field (.inr ⟨v,some (some b)⟩))

/-- Once the final nonnegative operand fits, the repeated scaling and its final addition fit too. -/
theorem adjust_fits (w : ℕ) (source : Raw e → ℕ) (h : ∀ i, source i < 2^w) (r : Raw e)
    (hout : (adjust e r).eval source < 2^w) : (adjust e r).Fits w source := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact h _
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · cases he : reference e v b with
    | none => simp [adjust,he,WidthExpr.Fits]
    | some u =>
      simp only [adjust,he,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval] at hout
      simp only [adjust,he,WidthExpr.Fits,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval]
      exact ⟨PoolCircuit.scale_fits w source _ _ (h _) (by omega),h _,hout⟩

/-- Static cost coefficient of all relative address computations at one seed. -/
noncomputable def adjustNodes := ∑ r : Raw e, (adjust e r).nodes

/-- The common adjustment frame returns all origin, terminal and paid-site
relative operands from one shared source, for every fitting input setting. -/
theorem exists_adjustFrame {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Raw e × Fin w), f.size ≤ source.size + 1 +
      Fintype.card S * (adjustNodes e * (100*(w+1)^2)) ∧
      ∀ x s r, let raw := fun i => value (fun j => source.eval x (s,i,j))
        (adjust e r).eval raw < 2^w → value (fun j => f.eval x (s,r,j)) = (adjust e r).eval raw := by
  let leaf (z : S × Raw e) := ((adjust e z.2).frame w).subst
    (Frame.initial (fun i : Raw e × Fin w => (z.1,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let picks (i : S × Raw e × Fin w) : Σ _ : S × Raw e, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select picks).subst source,?_,?_⟩
  · have hl (z : S × Raw e) : (leaf z).size ≤ (adjust e z.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (adjust e z.2).frame_size w
    have ht := Finset.sum_le_sum (s := Finset.univ) fun z _ => hl z
    have hsum : (∑ z : S × Raw e, (adjust e z.2).nodes*(100*(w+1)^2)) =
        Fintype.card S * (adjustNodes e*(100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
        adjustNodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [hsum] at ht
    simp only [Frame.subst_size,Frame.select_size]
    omega
  · intro x s r raw hout
    let localBits := fun i : Raw e × Fin w => source.eval x (s,i)
    have hval : (fun j => ((joint.select picks).subst source).eval x (s,r,j)) = ((adjust e r).frame w).eval localBits := by
      funext j
      simp [picks,he,leaf,localBits]
      congr 1
      funext i
      simp
    rw [hval]
    exact (adjust e r).frame_value w localBits (adjust_fits e w raw (fun _ => value_lt _) r hout)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedParallelOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Parallel

open Crossing Shortening PublicParallel CellAddresses

open scoped Classical

variable {copies D M np : ℕ} {P : Type} {bits : P → ℕ} (N : Fin copies → Network D P bits)
    (rows : ∀ i, (N i).Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (N i).Site)

/-- Row-major public port slots in a disjoint union, in child then port order. -/
def portRows (copies : ℕ) (p : P ↪ Fin np) : Fin copies × P ↪ Fin (copies*np) :=
  ((Function.Embedding.refl (Fin copies)).prodMap p).trans finProdFinEquiv.toEmbedding

abbrev union := Network.parallel N

noncomputable def fiber {I : Type} {X : I → Type*} (i : I)
    (localPred : X i → Prop) (globalPred : (Σ j,X j) → Prop)
    (iff' : ∀ x, localPred x ↔ globalPred ⟨i,x⟩)
    (tag : ∀ z, globalPred z → z.1 = i) :
    {x // localPred x} ≃ {z // globalPred z} :=
  Equiv.ofBijective (fun x => ⟨⟨i,x.val⟩,(iff' x.val).1 x.property⟩) ⟨by
    intro x y eq
    exact Subtype.ext (Sigma.mk.inj_iff.mp (congrArg Subtype.val eq) |>.2 |> eq_of_heq), by
    rintro ⟨⟨j,x⟩,hx⟩
    obtain rfl := tag ⟨j,x⟩ hx
    exact ⟨⟨x,(iff' x).2 hx⟩,rfl⟩⟩

/-- Each incident cable at the global copy-site is a cable of that copy. -/
noncomputable def incident : Incident (N i) v ≃ Incident (union N) ⟨i,v⟩ :=
  fiber (X := fun j => (N j).Edge) i (fun e => (N i).src e = v ∨ (N i).dst e = v)
    (fun z => (union N).src z = ⟨i,v⟩ ∨ (union N).dst z = ⟨i,v⟩)
    (fun e => by simp only [union,Network.parallel,Sigma.mk.inj_iff,heq_eq_eq,true_and])
    (fun _ h => h.elim (congrArg Sigma.fst) (congrArg Sigma.fst))

noncomputable def loops : (N i).InsideEdge id v ≃ (union N).InsideEdge id ⟨i,v⟩ :=
  fiber (X := fun j => (N j).Edge) i (fun e => (N i).src e = v ∧ (N i).dst e = v)
    (fun z => (union N).src z = ⟨i,v⟩ ∧ (union N).dst z = ⟨i,v⟩)
    (fun e => by simp only [union,Network.parallel,Sigma.mk.inj_iff,heq_eq_eq,true_and])
    (fun _ h => congrArg Sigma.fst h.1)

def boundaryIncident {Q : Type} {widths : Q → ℕ} (L : Network D Q widths) (u : L.Site) :
    Boundary L id u ≃ {z : Incident L u // L.src z.val ≠ L.dst z.val} where
  toFun e := ⟨⟨e.val.val,e.property⟩,e.val.property⟩
  invFun z := ⟨⟨z.val.val,z.property⟩,z.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def boundary : Boundary (N i) id v ≃ Boundary (union N) id ⟨i,v⟩ :=
  (boundaryIncident (N i) v).trans (((incident N i v).subtypeEquiv (fun z => by
    change ((N i).src z.val ≠ (N i).dst z.val) ↔ (Sigma.mk i ((N i).src z.val) : Σ j,(N j).Site) ≠ ⟨i,(N i).dst z.val⟩
    exact ⟨fun h he => h (eq_of_heq (Sigma.mk.inj_iff.mp he).2), fun h he => h (congrArg (Sigma.mk i) he)⟩)).trans (boundaryIncident (union N) ⟨i,v⟩).symm)

/-- Every global exterior port at the copy-site is one of its original exterior ports. -/
noncomputable def attached : Attached (N i) v ≃ Attached (union N) ⟨i,v⟩ :=
  Equiv.ofBijective (fun u => ⟨(i,u.val),congrArg (Sigma.mk i) u.property⟩) ⟨by
    intro x y h
    exact Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h)), by
    rintro ⟨⟨j,p⟩,hp⟩
    obtain rfl : j=i := congrArg Sigma.fst hp
    exact ⟨⟨p,by simpa [union,Network.parallel] using hp⟩,rfl⟩⟩

noncomputable def supplied : Supplied (N i) id v ≃ Supplied (union N) id ⟨i,v⟩ :=
  Equiv.sumCongr (boundary N i v) (attached N i v)

theorem supplyWidth (u : Supplied (N i) id v) :
    suppliedWidth (union N) id ⟨i,v⟩ (supplied N i v u) = suppliedWidth (N i) id v u := by cases u <;> rfl

theorem guessed : guessedSize (union N) id ⟨i,v⟩ = guessedSize (N i) id v := by
  unfold guessedSize
  rw [← (loops N i v).sum_comp]
  rfl

variable [Fintype P]

/-- Parallel composition retains the child's full virtual-site bit capacity. -/
theorem incoming_eq : incoming (Network.parallel N) ⟨i,v⟩ = incoming (N i) v := by
  unfold incoming
  rw [guessed N i v]
  congr 1
  unfold suppliedSize
  rw [← (supplied N i v).sum_comp]
  exact Finset.sum_congr rfl (fun z _ => supplyWidth N i v z)

end Packing.Inherited.Parallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalGridBlockHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch CellEntries
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (h : groups*copies = R+1)

/-- Number of original tiles in a bottom deck grid. -/
noncomputable abbrev tileCount (q depth : ℕ) := Fintype.card (Fin q → Deck (depth+2))

/-- Original integral processor block width for a bottom grid. -/
noncomputable abbrev inputBlockWidth (r n q depth : ℕ) := blockWidth (r*n) (tileCount q depth)

/-- The actual parallel array of repeated bottom wired grids with one
copy-sliced word per physical tile. -/
noncomputable abbrev groupedBottom :=
  Network.parallel fun _ : Fin groups =>
    (wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (tileCount q depth) => inputBlockWidth r n q depth) order copies

variable (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies * inputBlockWidth r n q depth))
    (retain : Retains (groupedBottom G q depth order position groups copies) L)

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridFineCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))
variable {C : Type} (cell : N.Site → C) (c : C)

variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ i, step i = (step j)⁻¹}
    {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) {s h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h)

/-- Uniform public upper bound on the number of actual retained vertices, also an
upper bound on the number of named unary positions in this one-copy cell. -/
def siteCapacity (V slots s h : ℕ) := blockWidth slots V + blockWidth s V +
  (8*(endpointBudget slots s V)*(h+1) + Nat.clog 2 V)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridWitnessBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

/-- Uniform capacity for old and inserted fine sites, in terms of the public
deck and batch parameters alone. -/
noncomputable def seedSiteCapacity (n r q depth : ℕ) :=
  siteCapacity (Fintype.card (Fin q → Deck (depth+2))) (r*n) (batchVolume n r) (q*(1+3*depth^3))

namespace WiredWitness

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessBudgetDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- One shared false and one shared true output, along with every input wire. -/
noncomputable def constants (σ : Type*) [Fintype σ] : Frame σ (σ ⊕ Bool) :=
  ((Frame.initial (id : σ → σ)).step (fun b : Bool => (.const b : Expr σ))).withInput

/-- Live input wire or the constant selected by the fixed public geometry bit. -/
theorem constants_eval {σ : Type*} [Fintype σ] (x : σ → Bool) :
    (constants σ).eval x = Sum.elim x id := by
  funext i
  cases i <;> simp [constants,StatementCircuit.Expr.eval]

/-- The shared constant stage has at most two Boolean gates. -/
theorem constants_size (σ : Type*) [Fintype σ] : (constants σ).size ≤ 2 := by
  unfold constants
  rw [Frame.withInput_size]
  simpa using (Frame.initial (id : σ → σ)).step_size_le (fun b : Bool => (.const b : Expr σ)) 1 (fun _ => le_rfl)

/-- Fixed most-significant-first bit projections of a word from the shared constants. -/
def constPins {σ : Type*} (w a : ℕ) (i : Fin w) : σ ⊕ Bool := .inr (a.testBit (w-1-i.val))

variable {σ : Type*} {s old n C d k w : ℕ} (F : Fields s old n C d k w σ)

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomGridBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

/-- The actual one-copy public host with its grouped exterior intervals. -/
noncomputable abbrev grouped : Network D A width := ((N.cellNetwork cell position).uniformGrid src dst H).packExternal width owner

/-- The actual fine supplied bit and its within-word index. -/
abbrev FineInput := Σ u : Supplied N cell v, Fin (suppliedWidth N cell v u)

/-- Read each fine supplied bit at its true channel lane or external slot. -/
noncomputable def publicLane :
    FineInput N cell v → InputLane (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v
  | ⟨.inl e,k⟩ =>
    .inl ⟨⟨pack.channel e.val,e.property.imp ((pack.src_eq e.val).trans) ((pack.dst_eq e.val).trans)⟩,
      (pack.address ⟨e.val,k⟩).2⟩
  | ⟨.inr p,_⟩ => .inr ⟨⟨(lane p.val).1,(aligned p.val).trans p.property⟩,(lane p.val).2⟩

/-- Translate the compact fine supplied order to the actual public grouped order. -/
noncomputable def publicIndex (k : Fin (suppliedSize N cell v)) :
    Fin (incoming (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v) :=
  sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner) channelID groupID v (publicLane N cell position pack width owner lane aligned v
    ((CellSlabs.ordinal (suppliedRow N cell v edgeID portID) (suppliedWidth N cell v)).symm k))

/-- Private fine-to-public copies are described only once, independently of the
number of copies in this bottom bundle. -/
noncomputable def fineTies (capFine : ℕ) : List Factor :=
  List.ofFn fun k : Fin (suppliedSize N cell v) =>
    compareUse (guessedSize N cell v+k.val)
      (capFine+(publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v k).val)

/-- Private one-bit truth factors for the unused fine-storage suffix. -/
def fineZeros (used capFine : ℕ) : List Factor :=
  (List.range (capFine-used)).map (fun k => GridPadding.zeroFactor (used+k))

/-- Local cable padding reads the same full grid word as the public repeat ties. -/
noncomputable def channelAddress (capFine : ℕ)
    (z : GridPadding.LocalLane (N := N.cellNetwork cell position) (H := H) (src := src) (dst := dst) v) : ℕ :=
  capFine + (sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner)
    channelID groupID v (.inl ⟨z.1,z.2⟩)).val

/-- The actual additional private rows: fine-to-public ties, storage zeroes and
unused channel bits. None of these checks receives a weighted source index. -/
noncomputable def wiring (capFine : ℕ) : List Factor :=
  fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine ++
    fineZeros (GridBoxes.stride N cell v) capFine ++
    GridPadding.factors pack v (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomGridRepeat
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- The public bottom network with all internal and grouped external widths repeated. -/
abbrev wide (copies : ℕ) : Network D A (fun p => copies*width p) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := copies*N.width e
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A public cable end or a grouped port attached to this site. -/
abbrev Row := Incident N v ⊕ Attached N v

/-- The one-copy width of the physical incidence word. -/
def rowWidth : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun a => width a.val)

/-- Base of the word in a one-copy canonical virtual site. -/
noncomputable def oneStart : Row N v → ℕ :=
  Sum.elim (wireStart N edges ports v) (portStart N edges ports v)

/-- Base in the repeated incidence area immediately following the private work slab. -/
noncomputable def wideStart (copies : ℕ) : Row N v → ℕ :=
  Sum.elim (wireStart (wide N copies) edges ports v) (portStart (wide N copies) edges ports v)

/-- The single public record for all copies and lanes of one physical word. -/
noncomputable def tie (copies capFine stride : ℕ) (r : Row N v) : Record :=
  .equal copies (rowWidth N v r)
    ⟨capFine+oneStart N edges ports v r,stride,1⟩
    ⟨copies*stride+wideStart N edges ports v copies r,rowWidth N v r,1⟩

/-- The public row directory contains exactly one record per physical incidence word. -/
noncomputable def ties (copies capFine stride : ℕ) : List Record :=
  Finset.univ.toList.map (tie N edges ports v copies capFine stride)

/-- The sparse public description is independent of the number of copies and widths. -/
@[simp] theorem ties_length (copies capFine stride : ℕ) :
    (ties N edges ports v copies capFine stride).length = Fintype.card (Row N v) := by
  simp [ties]

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewEpoch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog CellEntries
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Identify two recorded presentations of the same physical layout. -/
def Retains.ofEq {N M : Network D P bits} (h : N = M) : Retains N M :=
  h ▸ Retains.id N

variable {m rounds k : ℕ} [NeZero D] {E : Type} [Field E] [Fintype P] {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeCarry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel PackedHistogram ParseBatchSort VPVNP.VerifierNetwork Crossing
open scoped Classical

/-- One enable and one owner word per row, with independently named immutable payload pins. -/
abbrev Pins (Row Payload : Type*) (d : ℕ) := (Row × (Unit ⊕ Fin d)) ⊕ Payload

variable {Row Payload : Type*} [Fintype Row] [Fintype Payload] {copies V d d' : ℕ}
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
abbrev Source := Fin copies × Pins Row Payload d

noncomputable def lookup (i : Fin copies) :
    Frame (Source (Row := Row) (Payload := Payload) (copies := copies) (d := d)) (Row × Fin d') :=
  PackedLookup.lookup (layout (Fin V) Row) oldCode (fun v => fixed (newCode (flat i v)))
    (fun r j => .input (i,.inl (r,.inr j)))

/-- The degree and the row-padding cost of a single fixed owner translation. -/
def lookupCost (slots queries d d' : ℕ) : ℕ :=
  let b := Nat.clog 2 (slots+queries)
  2^b * ((d+1+d') + ((d'+b)+1+d) + b^2*(24*((d'+b)+1+d)+1) +
    d'*(60*d+16*d'+33) + b^2*(24*(d'+b)+1))

theorem lookup_size (i : Fin copies) :
    (lookup (Row := Row) (Payload := Payload) oldCode newCode i).size ≤ lookupCost V (Fintype.card Row) d d' := by
  have h := PackedHistogram.queries_size (layout (Fin V) Row)
    (fun v => fixed (σ := Source (Row := Row) (Payload := Payload) (copies := copies) (d := d)) (oldCode v))
    (fun v => fixed (newCode (flat i v))) (fun r j => .input (i,.inl (r,.inr j)))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [lookup,PackedLookup.lookup,lookupCost,Fintype.card_fin,Nat.mul_one] using h

/-- Contract of the public parallel transfer, including raw payload bits and the exact
site rectangle of every live child record. -/
structure Carries (f : Frame (Fin copies × Pins Row Payload d) (Fin copies × Pins Row Payload d')) : Prop where
  /-- Presence is the original child's computed presence, including live zero-width rows. -/
  active : ∀ x i r, f.eval x (i,.inl (r,.inl ())) = x (i,.inl (r,.inl ()))
  /-- The immutable history payload is preserved bit-for-bit. -/
  payload : ∀ x i z, f.eval x (i,.inr z) = x (i,.inr z)
  /-- A live row naming an old site now names the public parallel copy of the same site. -/
  owner : ∀ x i r (v : Fin V), value (fun j => x (i,.inl (r,.inr j))) = (oldCode v).val →
    value (fun j => f.eval x (i,.inl (r,.inr j))) = (newCode (flat i v)).val

/-- One fixed pass for all child arrays. The explicit cost depends on the public row and
site rectangles and word widths and is independent of the private one-copy data. -/
theorem exists_carry :
    ∃ f : Frame (Fin copies × Pins Row Payload d) (Fin copies × Pins Row Payload d'),
      f.size ≤ 1 + copies * lookupCost V (Fintype.card Row) d d' ∧ Carries oldCode newCode f := by
  obtain ⟨all,hsize,heval⟩ := exists_parallelFrames (lookup (Row := Row) (Payload := Payload) oldCode newCode)
  let pick (z : Fin copies × Pins Row Payload d') : Source (Row := Row) (Payload := Payload) (copies := copies) (d := d) ⊕
      (Σ _ : Fin copies, Row × Fin d') :=
    match z.2 with
    | .inl (r,.inl ()) => .inl (z.1,.inl (r,.inl ()))
    | .inl (r,.inr j) => .inr ⟨z.1,r,j⟩
    | .inr payload => .inl (z.1,.inr payload)
  let f := all.withInput.select pick
  refine ⟨f,?_,⟨?_,?_,?_⟩⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => lookup_size (Row := Row) (Payload := Payload) oldCode newCode i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hs
    simpa only [f,Frame.select_size,Frame.withInput_size] using hsize.trans (Nat.add_le_add_left hs 1)
  · intro x i r; simp [f,pick]
  · intro x i z; simp [f,pick]
  · intro x i r v hr
    simp only [f,Frame.select_eval,pick,Frame.withInput_eval_inr,heval]
    let request := fun (a : Row) (j : Fin d) => (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input (i,Sum.inl (a,Sum.inr j)) : VPVNP.VerifierNetwork.Expr (Fin copies × Pins Row Payload d))
    have h := PackedLookup.lookup_value (layout (Fin V) Row) oldCode
      (fun u => fixed (newCode (flat i u))) request x r v hr
    exact h.trans (fixed_value _ _)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B : Type*}

/-- Static field layout of a list of public records. The stored scalar width
belongs to the producing stage, and need not equal the later owner-key width. -/
structure Schema (R B : Type*) where
  /-- Source order in which this rectangle contributes to each site's row list. -/
  rows : List R
  /-- Each scalar has a fixed relocation role. -/
  tags : R → List Kind
  /-- Bit width at the stage at which the fields were frozen. -/
  width : R → ℕ
  /-- Actual immutable field bits inside the payload part of the pin array. -/
  pin : ∀ r, Fin (tags r).length → Fin (width r) → B

variable {d d' : ℕ} (S : Schema R B)

/-- The scalar and relocation tag actually stored for every field of this record. -/
def Schema.read (x : Pins R B d → Bool) (r : R) : List (Kind × ℕ) :=
  List.ofFn fun i : Fin (S.tags r).length => ((S.tags r)[i],value fun j => x (.inr (S.pin r i j)))

/-- Public owner word of a frozen row. -/
def owner (x : Pins R B d → Bool) (r : R) : ℕ := value fun j => x (.inl (r,.inr j))

/-- Extract the complete list of records tagged by one site, keeping every scalar of each row. -/
def Schema.atSite (x : Pins R B d → Bool) (key : ℕ) : List (List (Kind × ℕ)) :=
  S.rows.filterMap fun r => if x (.inl (r,.inl ())) ∧ owner x r = key then some (S.read x r) else none

variable {copies V : ℕ} [Fintype R] [Fintype B]
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
variable (f : Frame (Fin copies × Pins R B d) (Fin copies × Pins R B d'))
variable (carry : Carries oldCode newCode f) (x : Fin copies × Pins R B d → Bool)
variable (live : ∀ i r, r ∈ S.rows → x (i,.inl (r,.inl ())) = true → ∃ v, owner (fun z => x (i,z)) r = (oldCode v).val)

theorem flat_single {A T : Type*} [DecidableEq A] (L : List A) (v : A) (g : A → List T)
    (h : L.Nodup) :
    (L.flatMap fun i => if i=v then g i else []) = if v ∈ L then g v else [] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
    by_cases ha : a=v
    · subst a; simp [ih nd,absent]
    · simp [ha,Ne.symm ha,ih nd]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRetainedWork
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

/-- The successive installed interval programs on the route of an old site. -/
inductive Site.Retention : Site → Site → Type
  | refl (s : Site) : Site.Retention s s
  | layer {a s : Site} (prev : Site.Retention a s) {n : ℕ}
      (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read) :
      Site.Retention a (s.retain n cuts)
  | forced {a s : Site} (prev : Site.Retention a s) {n : ℕ} (read : Fin s.incoming → Option (Fin n)) :
      Site.Retention a (SewnField.stage s n (SewnField.intervals read))

namespace Site.Retention

variable {a s t : Site}

end Site.Retention

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (edgeID : p.layout.Edge ↪ Fin old)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

local notation3 (prettyPrint := false) "cut" => Layer.orderedCuts p edgeID portID v e bin perm binName positive first q nextID

/-- Append the actual stable-order interval program of a selected physical sewing step. -/
noncomputable def orderedRetention {birth s : Site} (past : birth.Retention s)
    (size : s.incoming = incoming p.layout v) :
    birth.Retention (s.retain (incoming (output e p bin perm positive first q).layout (.inl v)) cut) :=
  .layer past cut (layerRead e p bin perm positive first q v edgeID nextID portID ∘ Fin.cast size)
    ((Layer.ordered_covers p edgeID portID v e bin perm binName positive first q nextID).castOld size)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork

/-- Least power-of-two padding of a possibly empty physical table. -/
theorem pow_clog_le (n : ℕ) : 2^(Nat.clog 2 n) ≤ 2*(n+1) := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ j =>
    have smaller : 2^j < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    rw [pow_succ]
    omega

/-- Same cubic factor for the two stable cell-count histograms. -/
theorem histogram_cubic {s C k w W : ℕ} (hb : Nat.clog 2 (s+C) ≤ W) (hk : k≤W) (hw : w≤W) :
    histogramBudget s C k w ≤ 2^(Nat.clog 2 (s+C))*(500*(W+1)^3) := by
  unfold histogramBudget
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ((W+1+W)+((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+16*W+33)+W^2*(24*(W+W)+1)) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w q u : ℕ}

/-- Total public scalar volume before power-of-two padding. Private one-copy
body bits, multiplicities, and expanded repeated wire occurrences are excluded. -/
def Template.publicVolume (T : Template E I Orig s C) : ℕ :=
  1+s+C+T.atoms.length+T.recordSlots.length+T.chunkLabels.length+Fintype.card T.Fields+
    ∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes

/-- Canonical dimensions of the three native sorts. -/
def Template.publicDepth (T : Template E I Orig s C) := Nat.clog 2 (C+T.atoms.length+C)
/-- Power-of-two row width of the descriptor sort (three words per chunk). -/
def Template.chunkDepth (T : Template E I Orig s C) := Nat.clog 2 (C+3*T.chunkLabels.length+C)
/-- Power-of-two width of the chronological record-field source. -/
def Template.recordDepth (T : Template E I Orig s C) := Nat.clog 2 T.recordSlots.length

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWiredWitnessTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {D q depth R r pins link k a regs w e width : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+
      Wires.innerWidth r regs w e width ≤ k+1)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

/-- The shared zero-literal layout on the actual tape sorter and register-frame wires. -/
abbrev tapeTemplate (pins : ℕ) :=
  tapeWiring p (fun _ _ (_ : Fin a) => false)
    (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width)) pins link (k+1) fit

namespace WiredWitness

variable {s : ℕ} {order}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomGridSite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Private one-copy report padding also fixes the unused lanes before the final
absolute use-link descriptors are added to the cell. -/
def reportZeros (orig used cap : ℕ) : List Factor :=
  (List.range (cap-used)).map (fun k => GridPadding.zeroFactor (orig+used+k))

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "wireChecks" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- One immutable private list for all copies of the box. -/
noncomputable def stored (capFine capReport : ℕ) : List Factor :=
  let orig := capFine+incoming G v
  stage orig fs ++ wireChecks capFine ++ reportZeros orig (count fs) capReport

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomBoxInterpreter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- An original site with one arbitrary, already staged immutable private box and
one public tie per grouped incidence word. The native box record always has ID zero. -/
noncomputable def bornWith (copies capFine stride : ℕ) (box : List Factor) : Site :=
  ⟨copies*stride,incoming (wide N copies) v,[box],
    [[.box 0 0 copies stride] ++ ties N edges ports v copies capFine stride]⟩

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridOwnerBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)
    {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance ownerBankDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- All true fine verifier sites, including the equality sites on its chosen paths. -/
noncomputable abbrev routedFine := (wiredFine G d D W.trees).subdivide (wireRoutes position W.route)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEpochRoundDenseSiteRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Actual sewn fields carried by a true dense terminal histogram above the original site leaves. -/
noncomputable def siteRecords (S : F.SaveNames) {L δ : ℝ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (q : F.Hist flat) :
    RecordData (F.terminal flat q).pack.layout :=
  F.replayRecords S b le_rfl flat (fun i => (sites i).installedData (fields i)) q

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSelection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Terminal

open Cover Cover.AddressCircuit Shortening Epoch Epoch.Round Catalog PublicRelative PublicSegments
open PublicEndpoints Crossing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q a m : ℕ} (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
  (L : ℝ) {u : Fin m → Cover.Frame.SL} (hu : ∀ i, Cover.Frame.Clears (u i) a)

/-- A terminal pass returns the selected motion's one-hot name and the whole route table. -/
abbrev Selected (D m : ℕ) (Move : Type*) (q l V E w : ℕ) :=
  (Cube D → Fin m) ⊕ RouteRows.Pins Move q l V E w

/-- Explicit gate bound before absorbing the fixed motion and move lists into the constant. -/
def selectionCost (Move : Type*) [Fintype Move] (n q Cs ks Cm km d V E w : ℕ) : ℕ :=
  1 + n * (1+V*Cs*(d+3)^ks + 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
    (1+E*Cm*(d+3)^km)) + TerminalArgmin.cost Move n q (d+2) V E w

end PackedHistoryCircuit.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Epoch Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] BorderVNP.Epoch.Round.portFintype

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
  (S : SiteSchedule e) (enum : Fin q ≃ Cube D)

/-- All columns of a public terminal pass are certified on every occupied
input assignment of the schedule's last catalog. -/
def TerminalFrame {Data : Type} [Fintype Data] (d V E w : ℕ)
    (field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data)
    (f : Frame (Terminal.Input Data V E w) (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)) : Prop :=
  ∀ {P : Type} {bits : P → ℕ} {p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)}
    (dir : Directory p V E) (x : Terminal.Input Data V E w → Bool), dir.Reads (S.source.catalog S.rounds) field x →
    ∃ σ, S.Minimizes p σ ∧ (∀ τ, f.eval x (.inl τ) = decide (τ=σ)) ∧
      CandidateRows enum (S.finish_level d) (fun i => S.clears (σ i)) dir S.budget (f.eval x ∘ Sum.inr)

variable {S enum} {d V E w : ℕ} {Data : Type} [Fintype Data]
  {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
  {f : Frame (Terminal.Input Data V E w) (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
  {P : Type} [Fintype P] {bits : P → ℕ} {M : SiteMachine S d P bits}

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExteriorDriver
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellMacro CellMacro.Generator CellSparse CompactMachine CellDispatch

/-- The true, relatively addressed external slices of one prepared cell. -/
structure Field where
  /-- Number of supplied logical wire bits before the reports. -/
  width : ℕ
  /-- Ordered occupied intervals of that logical bank. -/
  spans : List Span
  /-- Raw reported counts and any source-use bits. -/
  tail : List Bool

/-- Bytes actually staged and fetched at the shared external interface. -/
def Field.bytes (e : Field) := encode e.width e.tail 0 e.spans

/-- The logical values presented to all original sparse directory operations. -/
def Field.values (e : Field) := expand e.width e.tail 0 e.spans

/-- The complete fixed private machine first restores the dense external slots, then
invokes the actual typed compiler, sparse generator and signed bytecode. -/
noncomputable def driver := CompactPacket.driver (Private.restore.seq CellPrivate.translate) 8 3

/-- The private work spent on restoring and reversing the logical bank. -/
def Field.restoreCost (e : Field) := Private.cost e.width e.tail 0 e.spans+2*e.values.length+1

/-- All true private work plus the actual sized burst reads. -/
noncomputable def clock (w : ℕ) (D : Directory) (k : ℕ) (e : Field) :=
  let payload := Packet.input D k e.bytes
  let ops := (withExternal e.values (D.program k)).expand []
  2*(3*((CompactFrame.pack w payload).length*w) +
    CompactPacket.generationCost 8 (Packet.bits D k) e.values (D.program k) (e.restoreCost+CellPrivate.translateClock D k) +
    (2*(stream ops).length+1)+budget ops)

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExteriorBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode

/-- Read an indirect sparse arena control word; register 61 retains the actual header. -/
def controlWord (r : Reg) (offset : Word 8) :=
  Code.block [.constant 63 offset,.binary .add 62 61 63,.load r 62]

/-- Load the ordinary owned-task and six-word bases, bucket starts and reserved
compressed output. The task loop only iterates over physically owned cells. -/
def setup : Code := .block [
  readFrame 40 62 63 90,readFrame 41 62 63 89,readFrame 61 62 63 92,
  controlWord 42 17,controlWord 43 31,controlWord 44 32,controlWord 45 34,
  controlWord 46 35,controlWord 47 36,.constant 48 0,.constant 53 1]

/-- Set the single-cell writer's six input registers from the actual table words. -/
def readOwned : Code := .block [
  .constant 54 6,.binary .mul 54 48 54,.binary .add 54 42 54,.load 50 54,
  .constant 55 2,.binary .add 54 54 55,.load 23 54,
  .constant 54 7,.binary .mul 54 48 54,.binary .add 49 41 54,
  .binary .add 49 49 55,.load 24 49,.binary .add 54 49 53,.load 25 54,
  .binary .add 24 24 23,.binary .sub 25 25 23,
  .binary .mul 54 50 55,.binary .add 54 43 54,.load 56 54,.binary .add 54 54 53,.load 57 54,
  .constant 55 3,.binary .mul 21 56 55,.binary .add 21 44 21,.binary .mul 22 57 55,.binary .add 22 21 22,
  .binary .mul 51 50 46,.binary .add 51 45 51,.copy 20 51,.binary .add 52 47 50]

/-- Publish the encoded external base and length in the original typed row,
plus the actual used length at the sparse-arena count word. -/
def publish : Code := .block [.binary .sub 54 20 51,.store 49 51,.binary .add 49 49 53,
  .store 49 54,.store 52 54,.binary .add 48 48 53]

/-- Compress one genuine cell and advance the compact task row. -/
def step : Code := .seq readOwned (.seq Native.write publish)

/-- The fixed native sparse exterior stage. Invoke it after the supplemental
descriptor prepass and immediately before the true typed initializer. -/
def prepare : Code := .seq setup (.whileLt 48 40 step)

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExteriorBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open Filter TeamScales CellMacro CellMacro.Generator CellSparse
open OAI.Computability.BorderVNP.RoutingISA.TypedBatch (compact_digits small_width)

/-- Word count and true transition cutoff for each physical compressed external burst. -/
def PrivateCallsAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w p U : ℕ, M ≤ TeamScales.width n (1/5) → E ≤ TeamScales.width n (1/4) → 0<w → w≤n →
    ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
    (∀ z ∈ f.spans, 0<z.bits.length) →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
    (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
    (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
    (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ TeamScales.width n (1/2) ∧ clock w D p f ≤ n^25

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedDenseCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Inherited
open scoped Classical

variable {D E : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (slot : N.Edge ↪ Fin E) (v : N.Site)

end Packing.InheritedBank

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Packing Packing.Inherited Packing.InheritedBank Shortening
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (j : Fin k) (v : (child j).pack.layout.Site)

variable [Fintype P]

omit [Field K] in
/-- A stored child's program has the same incoming capacity on the normalized input. -/
theorem input_incoming : incoming s.input.layout ⟨j,v⟩ = incoming (child j).pack.layout v :=
  (dense_incoming (raw child).layout s.slot ⟨j,v⟩).trans
    (Inherited.Parallel.incoming_eq (fun i => (child i).pack.layout) j v)

variable (data : ∀ i, RecordData (child i).pack.layout)

variable (e : PaidIdentity K D m) (q : s.Index e)

variable {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : Fin k × P ↪ Fin np)
    (binName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)
    (programs : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionHoles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

noncomputable def publicName (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- A vacant hop refers to the old padded cable's source site. The input
and output padded layouts may use different finite naming permutations. -/
noncomputable def stripeDummy (i : Fin ((⌈L/h⌉₊+1)*s.edges)) : (r.subdivided h).layout.Site :=
  .inl ((layout p.layout row.edge dummy).src (rowSlot (((edgeIndex s.edges ⌈L/h⌉₊).symm (publicName _ i)).1)))

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySubdivisionFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Shortening.PublicRelative Shortening.PublicSegments
open Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

def arrange {Y : Type*} {V E w : ℕ} :
    Fin E ⊕ Raw Y V E w w → (Fin V × Y) ⊕ (Fin E × CableBit w)
  | .inl i => .inr (i,.inl true)
  | .inr (.inl i) => .inr (i,.inl false)
  | .inr (.inr (.inl v)) => .inl v
  | .inr (.inr (.inr (i,b))) => .inr (i,.inr b)

/-- Chart and coordinate pins at the initial subdivision level. -/
noncomputable abbrev SiteFields (D q d : ℕ) (L h : ℝ) :=
  ProductSlots q (d+1) ⊕ ↥(SiteRoutes.startingSites (Cube D) L h)

variable {D q : ℕ} (enum : Fin q ≃ Cube D) {L h : ℝ}

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewEnriched
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round CellEntries PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] {bits : P → ℕ} {e : PaidIdentity K D m}

/-- The saved cable numbering gives the actual layout isomorphism of each
branch, even when the state keeps additional data beyond its placed pack. -/
noncomputable def namesStorage {k b : ℕ} {I : Type} [Fintype I] {A : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (names : F.SaveNames) :
    DenseReplay.Saved F := fun i c q => by
  rw [names.stored i c q]
  exact Storage.dense _ (names.number i c q)

variable {d : ℕ} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type*}
    {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (flat : Fin (S.fanIn^S.rounds) → A 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    (originalPack : ∀ i, (initial i).pack = input i)

/-- Installation sends an original host to its old endpoint in the
particular routed equality subdivision chosen for this public input. -/
noncomputable def enrichedInstalledHosts (i : Fin (S.fanIn^S.rounds)) :
    Retains (input i).layout (view 0 (flat i)).pack.layout := by
  let data := initial i
  let original := Retains.ofEq (congrArg Pack.layout (originalPack i).symm)
  let installed := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes S.radius)).trans installed)

/-- The address of each original host in the stored output of this
particular enriched histogram, including its true leaf subdivision. -/
noncomputable def enrichedHistoryHosts (names : F.SaveNames) (q : F.Hist flat) :
    Retains (parallelPacks input).layout (flattenPack S.rounds (F.terminal flat q).pack).layout :=
  (Retains.parallel (enrichedInstalledHosts flat initial originalPack)).trans
    (normalizedHosts F (namesStorage F names) flat q)

variable [Fintype P] {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}

/-- Original addresses on the output returned for the given native index,
with the initial layout and leaf names read from this execution itself. -/
noncomputable def enrichedEpochHosts {F : S.EnrichedProgram d view}
    (run : SiteSchedule.EnrichedExecution F input route) (names : F.SaveNames) (q : F.Hist run.flat) :
    Retains (parallelPacks input).layout (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  enrichedHistoryHosts F run.flat run.initialSites run.originalPack names q

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] (deep : S.floor+1+S.drop*T ≤ start)
    (good : ∀ t, State S start P bits shape W t → Prop)
    (V : ℕ → ℕ → Type) [∀ t i, Fintype (V t i)] (w : ℕ → ℕ → ℕ)

/-- The fixed public node program and its compiled physical frames at each
active outer depth, before the child states or their histograms are chosen. -/
abbrev Machine := ∀ t (ht : t<T), Epoch deep ht good (V t) (w t)

namespace Machine

variable {deep good V w} (M : Machine deep good V w)

/-- The same choice as an epoch family for the repeated physical pack history. -/
noncomputable def epoch (t : ℕ) (c : Fin (fan S) → Admissible good t) : ProfileSum (Admissible good (t+1)) :=
  if ht : t<T then (M t ht).choice c else ⟨Empty,inferInstance,Empty.elim⟩

/-- Fixed guess pins of one full inner count tree at each outer node. -/
abbrev Guess (S : SiteSchedule e) (start : ℕ) (w : ℕ → ℕ → ℕ) (t : ℕ) :=
  Slot S.fanIn (Count S start t (w t)) S.rounds

/-- One copy of each level's actual subdivision, inner traversal and terminal placement. -/
noncomputable def steps : Steps (fan S) T W (Guess S start w) :=
  fun t ht => wrappedEpoch (M t ht).pre (M t ht).step (M t ht).post

omit [Fintype P] [∀ t, Fintype (W t)] in
theorem flat_repeat (a : Admissible good 0) (n : ℕ) :
    leavesEquiv (fan S) _ n (fun _ => a) = repeatLeaf (fan S) a n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun _ => ih

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedEnrichedEpochRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (fields : ∀ i, RecordData (input i).layout)

/-- Input box fields transported to the very input installed at this leaf. -/
def inputFields (i : Fin (S.fanIn^S.rounds)) : RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- The installed metadata in the selected output of this native histogram. -/
noncomputable def recordFields (names : F.SaveNames) (q : F.Hist run.flat) :
    RecordData (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  let r := F.siteRecords names run.flat run.initialSites (run.inputFields fields) q
  ⟨r.prior,r.payload⟩

end PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution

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

namespace BoxRoster

/-- Child-major rectangle of the previous public descriptors. -/
def parallel {α : Type*} {k s : ℕ} (known : Fin k → Fin s → List α) (r : Fin (k*s)) :=
  let z : Fin k × Fin s := finProdFinEquiv.symm r
  known z.1 z.2

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- The body fixed by each publicly named template. Its paid entry uses the
actual crossing identity's coefficient dictionary, for all profile counts. -/
noncomputable def template : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨a,v⟩) => [[PaidBox.tableFactor e number a v]]

/-- Static descriptor rectangle after a complete seed population is installed. -/
noncomputable def sewn {s n : ℕ} (known : Fin s → List (List Factor)) (i : Fin (siteCapacity e s n)) :=
  match (finSumFinEquiv.symm i : Fin s ⊕ Fin (n*Fintype.card (TemplateSite e))) with
  | .inl r => known r
  | .inr t => template e number ((Fintype.equivFin _).symm (finProdFinEquiv.symm t).2)

/-- The native site roster after the fixed sequence of inner rectangles. At
each combining step the same predecessor array appears once per physical child. -/
noncomputable def steps {b k : ℕ} {V : ℕ → ℕ} (seeds : Fin b → ℕ)
    (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (seeds i))
    (base : Fin (V 0) → List (List Factor)) : (j : ℕ) → Fin (V j) → List (List Factor)
  | 0 => base
  | j+1 => if h : j<b then fun r =>
      let ix : Fin b := ⟨j,h⟩
      sewn (s := k*V j) (n := seeds ix) e number
        (parallel (k := k) (s := V j) (fun _ => steps seeds rect base j)) (Fin.cast (rect ix) r)
    else fun _ => []

variable [NeZero D] {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (names : A → ℕ) {s n ne np : ℕ}
    (oldSite : p.layout.Site ↪ Fin s) (seed : A ≃ Fin n) {ns : ℕ}
    (used : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

end BoxRoster
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomBoxBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical

/-- Public bit reservation for one box whose factor count and relative stride
are both at most the indicated capacity. -/
def bodyBudget (capacity : ℕ) : ℕ := (1+19*capacity)*(2*(max 8 capacity).size+2)

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)








end Packing.BottomGridBank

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

/-- The actual directory which the first checked stage reads at an epoch boundary. -/
noncomputable def initialDirectory {d : ℕ} {P : Type} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site) (hh : 0<h) :
    Directory (r.initialPlacedPack hh) (s.subdivide ⌈L/h⌉₊).sites (s.subdivide ⌈L/h⌉₊).edges :=
  ⟨(row.siteRoutes r h).site,(row.siteRoutes r h).edge,stripeDummy p r row dummy⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomStride
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamScales VPVNP.BurstRAM CellMacro CellSparse

/-- Each unpacked private argument has its own address window. The bound is
independent of its actual source directories and guessed report bits. -/
def scratchWindow (n : ℕ) := (n+1)^2

/-- A packed private call uses no more than the physical square-root probe
bound, hence fits this integral length-only window. -/
def burstWindow (n : ℕ) := n+1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedOuter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Epoch Epoch.Round Cover Shortening Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- The site injection on the actual outer node uses the branch index
of its inner program on the supplied complete child states. -/
noncomputable def enrichedStepHosts {n : ℕ} (hn : n<T) (child : Fin (fan S) → Admissible good n) :
    ∀ q : (M.epoch n child).Index, Retains (parallelPacks fun i => (child i).val.pack).layout
      ((M.epoch n child).term q).val.pack.layout := by
  unfold Machine.epoch
  rw [dite_eq_left hn]
  exact enrichedEpochHosts ((M n hn).run child) (M n hn).saveNames

variable (bottom : Admissible good 0)

/-- Prefix the original host's address by its child number at each
active outer node and follow the particular inner histogram there. -/
noncomputable def enrichedNestedHosts :
    (n : ℕ) → (hn : n ≤ T) → (q : (packHistory bottom M.epoch n).Index) →
    Retains (parallelLeaves (fun _ : Unit => bottom.val.pack) n (leavesEquiv (fan S) Unit n fun _ => ())).layout
      ((packHistory bottom M.epoch n).term q).val.pack.layout
  | 0, _, _ => Retains.id _
  | n+1, hn, q => by
    let H := packHistory bottom M.epoch n
    let child := fun i : Fin (fan S) => H.term (q.1 i)
    exact (Retains.parallel fun i => enrichedNestedHosts n (Nat.le_of_succ_le hn) (q.1 i)).trans
      (enrichedStepHosts M (Nat.lt_of_succ_le hn) child q.2)

/-- Original host addresses in the flattened physical terminal of the exact
assigned geometry history, in the public row-major order of the copies. -/
noncomputable def enrichedOuterHosts (q : (packHistory bottom M.epoch T).Index) :
    Retains (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout
      (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout :=
  (flatOriginal (fun _ : Unit => bottom.val.pack) T (fun _ => ())).trans
    (enrichedNestedHosts M bottom T le_rfl q).flat

variable (q : (packHistory bottom M.epoch T).Index)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedOriginalDescriptionRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

/-- The row-major description numbering of the original bundle/site array. -/
def descriptionOrder {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (bottom : Pack D P bits K)
    (bundles sites entries : ℕ) (count : entries = bundles*sites) (order : Fin sites ≃ bottom.layout.Site) :
    Fin entries ≃ (parallelPacks fun _ : Fin bundles => bottom).layout.Site :=
  (finCongr count).trans (finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin bundles)).prodCongr order).trans (Equiv.sigmaEquivProd (Fin bundles) bottom.layout.Site).symm))

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (q : (packHistory bottom M.epoch T).Index)

/-- The physical receiving vertex of every real private description in the
native delivery directory. Distinct rows have distinct retained vertices. -/
noncomputable def originalDescriptionRows (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site) :
    Fin dir.entries ↪ (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site :=
  (descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order).toEmbedding.trans
    (enrichedOuterHosts M bottom q).site

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSewnTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- The actual registered handoff/sorter wiring with the chosen program and site literals. -/
abbrev wiring (pins : ℕ) := tapeWiring p free
  (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := ec) (W := width)) pins link (k+1) fit

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance batchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))

end Diagonal.CellEntries.SewnTape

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

/-- Use the attained inner state as the terminal frame's input and return all route columns
at their prescribed outer indices. -/
noncomputable def terminalPost : Frame (X ⊕ Y) (RouteRows.Pins Move q (b+1) outer.sites outer.edges w) :=
  (f.subst (Frame.initial Sum.inr)).select (Sum.inr ∘ returnedPin hlev hshape)

end Frame

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t V E w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {budget : ℕ → ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    {A : ℕ → Type u} {view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) A}
    {F : S.EnrichedProgram (offset S start t) view}
    {Data : Type} [Fintype Data]
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (flat : Fin (fan S) → A 0) (words : A S.rounds → Terminal.Input Data V E w → Bool)

/-- The calibrated terminal pass, including its one-hot motion output. -/
noncomputable abbrev TerminalCircuit (S : SiteSchedule e) (Data : Type) [Fintype Data] (d V E w : ℕ) :=
  Frame (Terminal.Input Data V E w) (Terminal.Selected D S.motions ↥(allowedMoves (Cube D) S.budget)
    (Fintype.card (Cube D)) (d+2) V E w)

/-- The native execution and the exact assigned successor on each of its actual histories. -/
structure Returned
    (post : Frame ((Fin (fan S) × Pins S start shape w t) ⊕ Terminal.Input Data V E w)
      (Pins S start shape w (t+1)))
    (dir : ∀ a, Directory (view S.rounds a) V E) (hshape : shape (t+1) = ⟨V,E⟩) where
  /-- The enriched execution on the supplied child packs with their routes at the starting inner level. -/
  run : SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c)
  leaves : run.flat = flat
  /-- Site and cable row numbers of the flattened terminal pack for each attained histogram. -/
  rows : ∀ q : F.Hist run.flat, Rows (shape (t+1)) (flattenPack S.rounds (F.terminal run.flat q).pack).layout
  /-- Endpoint used for the dummy loop at each vacant cable row of the returned pack. -/
  dummy : ∀ q : F.Hist run.flat, Fin (shape (t+1)).edges → (flattenPack S.rounds (F.terminal run.flat q).pack).layout.Site
  rows_eq : ∀ q : F.Hist run.flat, rows q = returnedRows hshape
    (Terminal.boundaryRows (dir (run.root q))).flatten
  dummy_eq : ∀ q : F.Hist run.flat, dummy q = returnedDummy
    (p := flattenPack S.rounds (F.terminal run.flat q).pack) hshape (dir (run.root q)).dummy
  closed : ∀ q : F.Hist run.flat, Good budget (t+1) (State.mk
    (flattenPack S.rounds (F.terminal run.flat q).pack)
    (reindexRoutes (levels S deep ht).2.1 (run.output.out q).routes.flatten) (rows q) (dummy q)
    (post.eval (Sum.elim (childWords c) (words (run.root q)))))

section Attachment

variable {deep ht c flat words} {post} {dir} {hshape}

end Attachment

variable {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level (offset S start t) S.rounds+1) → Data}

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryMeasuredMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {O : ℕ → Type} [∀ t, Fintype (O t)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
    {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits (SelectedSchedule.boundary S start) O t → Prop}

/-- The compiler's local cost receipts, measured on precisely the frames in
the enriched machine. All rounds, including the final rounded row directory,
use the reserved processor word width. -/
structure LocalSizes (A a B b J j : ℕ) (M : Machine deep good V (fun _ _ => 60*logWidth r n)) : Prop where
  subdivision : ∀ t ht, (M t ht).pre.size ≤ startCost (Fintype.card (Cube D)) (SelectedSchedule.interiors S) A a
    (fan S) (S.high (offset S start t)) (60*logWidth r n) (SelectedSchedule.boundary S start t)
  terminal : ∀ t ht, (M t ht).post.size ≤ finishCost B b (offset S start t) (60*logWidth r n)
    (SelectedSchedule.boundary S start (t+1))
  round : ∀ t ht i (hi : i<S.rounds),
    let W := rowWork J (CoverScale.sites (Cube D) start) (logWidth r n) j ((SelectedSchedule.before S start t i).parallel S.fanIn)
    ((M t ht).step i hi).size + (2*S.fanIn+4) ≤ W
  counts : ∀ t (_ : t<T) i (_ : i<S.rounds), Fintype.card (Count S start t (fun _ => 60*logWidth r n) i) ≤
    rowWork J (CoverScale.sites (Cube D) start) (logWidth r n) j ((SelectedSchedule.before S start t i).parallel S.fanIn)

variable (S) (A a B b J j Q : ℕ)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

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

/-- A named leaf of the physical shortening program installed above the given outer children. -/
noncomputable abbrev Inner (S : SiteSchedule e) (start t : ℕ) (V E cap : ℕ → ℕ) (w : ℕ)
    (P : Type) [Fintype P] (bits : P → ℕ) (j : ℕ) :=
  NamedState.Admissible (S.source.NamedGood (P := Port (fan S) P t) (bits := width bits (fan S) t)
    (k := S.fanIn) (Extra := fun _ => Unit) S.last (S.high (offset S start t)) V E w cap (fun _ _ => True)) j

/-- The native leaves, their actual input routes, and every word written by the shared frame. -/
structure Inputs (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (budget V E cap : ℕ → ℕ) (w : ℕ)
    (pre : Frame (Fin (fan S) × Pins S start shape w t)
      (Fin (fan S) × S.source.StatePins S.last (S.high (offset S start t)) V E w 0))
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) where
  siteWidth : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites
  edgeWidth : E 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).edges
  /-- The admissible round-zero states produced by subdividing the outer children. -/
  flat : Fin (fan S) → Inner S start t V E cap w P bits 0
  /-- The original packs and routes whose subdivisions give the placed round-zero states. -/
  initialSites : ∀ i, InitialSites (flat i).val.placed S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = (c i).val.pack
  originalRoutes : ∀ i, HEq (initialSites i).routes (routes deep ht c i)
  originalPotential : ∀ i, (initialSites i).routes.potential S.weight = (routes deep ht c i).potential S.weight
  names : ∀ i, HEq (flat i).val.names (RouteRows.initialDirectory (c i).val.pack (routes deep ht c i)
    (c i).val.rows (c i).val.dummy S.radius_pos)
  initialWords : ∀ i, (fun j => pre.eval (childWords c) (i,j)) = (flat i).val.words

def routePin {M : Type} {q V E w a b : ℕ} (h : a=b) :
    RouteRows.Pins M q (b+1) V E w → RouteRows.Pins M q (a+1) V E w := by cases h; exact id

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

/-- Actual geometric projection of the admissible named state. -/
noncomputable abbrev namedView (j : ℕ) (x : (NamedState.Admissible (p.NamedGood last high V E w cap keep) j)) := x.val.placed

/-- Every input cable uses its actual sparse name within its child rectangle. -/
noncomputable abbrev childSlots (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)) : CableSlots (raw fun j => (c j).val.placed) :=
  ⟨k*E i.val,parallelName fun j => (c j).val.names.cables⟩

set_option genInjectivity false in
/-- The complete named program and its selected, measured, circuit-correct
stages. The original sparse input and destination rows remain explicit. -/
structure NamedRun (nodes : ∀ i : Fin b, p.Node last high V E w k i) where
  /-- The normalized physical history on its actual admissible named arrays. -/
  program : Normalized.Program (A := NamedState.Admissible (p.NamedGood last high V E w cap keep))
    (depth := p.asPath.depth last high) (B := fun i => (p.pattern i).bins.Bin) e (p.namedView last high V E w cap keep)
  /-- Every attained count fits the public histogram width. -/
  fits : program.Fits (fun _ => w)
  /-- The real shared node circuit enforces the exact histogram encoder. -/
  correct : LocalCorrect (program.codec fits) (NamedState.represents (good := p.NamedGood last high V E w cap keep)) (p.namedKernels last high V E w nodes)
  /-- The selected labels and motions from the actual child words. -/
  selected : ∀ (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val)),
    (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val.placed) hk
  /-- The physical stage is the one installed on these words and input names. -/
  installed : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val), p.InstalledStage last high (p.namedView last high V E w cap keep) hk i c (selected i c) (p.childSlots last high V E w cap keep i c) (program.stage i c)
  /-- Actual sparse destination rows used on each history. -/
  directory : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e),
    Directory ((program.stage i c).result e q) (V (i.val+1)) (E (i.val+1))
  /-- The seed rectangle of the actual public compiler. -/
  seedCount : Fin b → ℕ
  /-- Static seed numbering shared by the population pass, output site names and output cables. -/
  seedCode : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (p.pattern i).bins
    (p.asPath.depth last high (i.val+1)) ≃ Fin (seedCount i)
  /-- The old-only intermediate frame of the very same selected node. -/
  operands : ∀ i : Fin b, Shortening.PublicDenseReceipt.Operands (Fin k × p.StatePins last high V E w i.val)
    (Shortening.PublicDenseReceipt.Seed (p.pattern i).bins (p.asPath.depth last high (i.val+1))) D (k*E i.val) w
  /-- The actual bin key is a deck address followed by the fixed relative bin tag. -/
  keyBits : ∀ i, (operands i).keyBits = Shortening.PublicDenseReceipt.operandBits D (p.pattern i).bins.Bin
    (p.asPath.depth last high (i.val+1))
  /-- All gates of the old-only operand table are covered by this actual geometry pass. -/
  operand_size : ∀ i, (operands i).frame.size ≤ (nodes i).size
  /-- The complete table computed from the assigned child words describes this chosen stage. -/
  operand_read : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val),
    (operands i).OnStage e (program.stage i c) (parallelName fun j => (c j).val.names.sites)
      (parallelName fun j => (c j).val.names.cables) (seedCode i) (fun z => (c z.1).val.words z.2)
  /-- Both site and cable numbers use the source table's own fixed seed ordering. -/
  numbered : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) hist,
    (∀ v, ((directory i c hist).sites v).val = (siteRows e (program.stage i c).input
      (parallelName fun j => (c j).val.names.sites) (seedCode i).toEmbedding v).val) ∧
    ∀ z, ((directory i c hist).cables z).val = (program.stage i c).cableNumber e (seedCode i).toEmbedding hist z
  /-- The stored network is the exact dense reindexing at its assigned rows. -/
  stored : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e), (program.advance i c q).val.placed = ((program.stage i c).result e q).dense (directory i c q).cables

  /-- The actual saved state carries the very same sparse site and cable directory. -/
  saved_names : ∀ (i : Fin b) (c : Fin k → NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val) (q : (program.stage i c).Index e),
    HEq (program.advance i c q).val.names (directory i c q).dense

/-- The exact destination names consumed by quantitative geometry and record replay. -/
noncomputable def NamedRun.saveNames {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) : r.program.SaveNames where
  capacity := fun i _ _ => E (i.val+1)
  number := fun i c q => (r.directory i c q).cables
  stored := r.stored

/-- Any extra payload invariant can be extended on the exact serialized bits
of an attained node. The common geometric, record and directory invariants
are discharged by the physical kernel itself. -/
def RetainsNamed : Prop :=
  ∀ (i : Fin b) (c : Fin k → (NamedState.Admissible (p.NamedGood last high V E w cap keep) i.val))
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val.placed) hk)
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => (c j).val.placed)),
    p.InstalledStage last high (p.namedView last high V E w cap keep) hk i c sel (p.childSlots last high V E w cap keep i c) s →
    ∀ (q : s.Index e) (dir : Directory (s.result e q) (V (i.val+1)) (E (i.val+1)))
      (z : p.StatePins last high V E w (i.val+1) → Bool),
      dir.dense.Reads (p.catalog (i.val+1)) (segmentField (factorEnum D) (p.catalog (i.val+1)) rfl) z →
      ∃ x : Extra (i.val+1), keep (i.val+1) ⟨(s.result e q).dense dir.cables,dir.dense,z,x⟩

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedCompilation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PreparedBins Shortening.PublicRelative Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (budget V E cap : ℕ → ℕ) (w : ℕ)
    (endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩)

local notation "high" => S.high (offset S start t)
local notation "stagePins" => S.source.StatePins S.last high V E w
local notation "admitted" => Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget)
local notation "named" => Inner S start t V E cap w P bits

set_option maxHeartbeats 650000 in
set_option genInjectivity false in
/-- One physical compilation. Its source program and its installed input and
output directories remain available alongside the Boolean frames. -/
structure Compilation (nodes : ∀ i : Fin S.rounds, S.source.Node S.last high V E w S.fanIn i) where
  /-- The actual measured normalized stages selected by these physical node frames. -/
  program : S.source.NamedRun (P := Port (fan S) P t) (bits := width bits (fan S) t) (Extra := fun _ => Unit)
    S.last high V E w cap (fun _ _ => True) S.positiveFanIn nodes
  /-- The batched true subdivision circuit. -/
  pre : Frame (Fin (fan S) × Pins S start shape w t) (Fin (fan S) × stagePins 0)
  /-- Both the one-hot selected motion and the physical route columns on each terminal input. -/
  terminal : TerminalCircuit S (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
    (S.level (offset S start t) S.rounds+1) ⊕ ↥(S.source.catalog S.rounds))
    (offset S start t) (V S.rounds) (E S.rounds) w
  /-- The compiled terminal site selection with its publicly returned route columns. -/
  post : Frame ((Fin (fan S) × Pins S start shape w t) ⊕ stagePins S.rounds) (Pins S start shape w (t+1))
  post_size : post.size = terminal.size
  /-- The actual input pack, original routes, and installed directory for each child tuple. -/
  input : ∀ c : Fin (fan S) → admitted t, Inputs deep ht budget V E cap w pre c
  /-- All attained terminal histories retain their true sparse directory after the public return. -/
  returned : ∀ c, Returned (F := program.program) deep ht c (input c).flat
    (fun a : named S.rounds => a.val.words) post (fun a => a.val.names) endShape
  selected : ∀ c q τ, terminal.eval (((returned c).run.root q).val.words) (.inl τ) = decide (τ = (returned c).run.selected q)

variable {deep ht budget V E cap w endShape}

open scoped BorderVNP.Epoch.Cube in
set_option maxHeartbeats 800000 in
/-- The enriched outer node generated by this compilation, acting on every
admissible tuple and retaining the complete assigned post-frame output. -/
noncomputable def Compilation.epoch
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes) :
    Epoch deep ht (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) stagePins (fun _ => w) where
  Inner := named
  view := fun _ a => a.val.placed
  F := A.program.program
  saveNames := A.program.saveNames
  records i c := (A.program.installed i c).records
  room := A.program.fits
  pins := fun _ a => a.val.words
  pre := A.pre
  step := S.source.namedKernels S.last high V E w nodes
  post := A.post
  checked := A.program.correct
  run c := (A.returned c).run
  initial c i := (A.input c).initialWords i |>.trans (congrArg (fun f : Fin (fan S) → named 0 => (f i).val.words)
    (A.returned c).leaves.symm)
  rows c := (A.returned c).rows
  dummy c := (A.returned c).dummy
  closed c := (A.returned c).closed

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual allocated rectangle at every outer boundary of this schedule. -/
noncomputable abbrev boundaryShape (start : ℕ) := epochRows e S.fanIn S.rounds (interiors S)
  (seedCount S start) (bottom (D := D) start)

variable {S} {P : Type} [Fintype P] (bits : P → ℕ) {start T : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (w : ℕ)

local notation "height" => fun t => S.high (offset S start t)
local notation "siteSlots" => fun t j => Shape.sites (before S start t j)
local notation "edgeSlots" => fun t j => Shape.edges (before S start t j)
local notation "outerRows" => boundaryShape S start

/-- Source compilation data for all active epochs on the allocated processor.
Each node retains its own literal gate lists, native inner history and physical
input/output row receipts. -/
structure Compiled where
  /-- Canonical nodes for each depth and each internal shortening stage. -/
  nodes : ∀ t, t<T → ∀ i : Fin S.rounds, S.source.Node S.last (height t) (siteSlots t) (edgeSlots t) w S.fanIn i
  /-- Batched subdivision, installed measured nodes, and the minimizing terminal frame. -/
  atLevel : ∀ t ht, Boundary.Compilation (bits := bits) deep ht budget (siteSlots t) (edgeSlots t) (cap t) w
    (show outerRows (t+1) = ⟨siteSlots t S.rounds,edgeSlots t S.rounds⟩ from rfl) (nodes t ht)

variable {bits deep budget cap w} (C : Compiled bits deep budget cap w)

/-- The actual machine on the selected schedule at all active outer levels. -/
noncomputable def Compiled.machine : Machine deep (Boundary.Good (bits := bits) (shape := outerRows) (w := w) budget)
    (fun t => S.source.StatePins S.last (height t) (siteSlots t) (edgeSlots t) w) (fun _ _ => w) :=
  fun t ht => (C.atLevel t ht).epoch

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewNumericName
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open PackedHistoryCircuit Epoch Epoch.Round CellEntries PublicCapacity TeamContraction
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} (program : Factory.Dense.Programs S)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (count : (Factory.ofDenseSchedule program).fan^T*copies = R+1)

/-- The fixed reserved rectangles of the actual grouped deck grid. -/
noncomputable abbrev bottomShape (axes gridDepth : ℕ) :=
  gridShape (GridHosts.tileCount axes gridDepth) (Fintype.card (Direction axes))

/-- The actual grouped bottom grid uses the supplied tile order for its site
names and the tile/direction product for its cable names. -/
noncomputable def groupedGridRows (copies : ℕ) :
    Rows (bottomShape axes gridDepth) ((wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies) where
  site := order.symm.toEmbedding
  edge := ((Equiv.prodCongr order.symm (Fintype.equivFin (Direction axes))).trans finProdFinEquiv).toEmbedding

variable (bottom : (Factory.ofDenseSchedule program).State
    (fun _ : Fin (GridHosts.tileCount axes gridDepth) => copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryPrivateNamedRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Parallel

open Shortening.Adaptive

/-- Capacity of the nested copy-and-port rectangle. -/
def nestedCapacity (k cap : ℕ) : ℕ → ℕ
  | 0 => cap
  | n+1 => k*nestedCapacity k cap n

/-- One public row per nested free port, using the same stride as each parallel step. -/
def nestedPorts {P : Type} {np : ℕ} (k : ℕ) (port : P ↪ Fin np) :
    (n : ℕ) → Port k P n ↪ Fin (nestedCapacity k np n)
  | 0 => port
  | n+1 => portRows k (nestedPorts k port n)

end Packing.Inherited.Parallel

namespace PackedHistoryCircuit.Normalized.SourcePath

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Packing Packing.Inherited
open Epoch Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {p : SourcePath b e h H ν}
    {V E cap : ℕ → ℕ} {Extra : ℕ → Type*}
    {keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (port : P ↪ Fin np)
    (seeds : ∀ i : Fin b, ((Cube D → Deck (p.asPath.depth last high (i.val+1)+1)) × (p.pattern i).bins.Bin) → ℕ)

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHistoryCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Diagonal
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

/-- The actual outer rectangle of the published site and cable state. -/
noncomputable abbrev boundary (start t : ℕ) := epochRows e S.fanIn S.rounds (interiors S) (seedCount S start)
  (bottom (D := D) start) t

/-- The row-major port arity inside an epoch. The repeated original bundle has one grouped port per tile. -/
noncomputable def portSlots (start t j : ℕ) :=
  S.fanIn^j*((S.fanIn^S.rounds)^t*CoverScale.sites (Cube D) start)

/-- Literal integer cardinality recurrence of a parallel tape followed by a fresh block. -/
def combineSlots (fan : ℕ) (fresh : ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | j+1 => fan*combineSlots fan fresh base j+fresh j

/-- Literal cardinality recurrence of subdivision followed by the complete inner path. -/
def epochSlots (fan rounds : ℕ) (sub : ℕ → ℕ) (fresh : ℕ → ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | t+1 => combineSlots fan (fresh t) (epochSlots fan rounds sub fresh base t+sub t) rounds

end Packing.Inherited.FrozenTape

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

theorem seedCard : r.seedCount i = Fintype.card Seeds := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (r.seedCode i)).symm

/-- The single common static seed enumeration for all site and cable emitters
at this stage, expressed in the true cardinality of its type. -/
noncomputable def directorySeed : Seeds ≃ Fin (Fintype.card Seeds) :=
  (r.seedCode i).trans (finCongr (seedCard r i))

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookSection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

noncomputable abbrev dense_C352 := densePack p slot
noncomputable abbrev which_C352 := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev priorID_C352 := CutCircuit.denseRows p.layout slot
noncomputable abbrev orient_C352 := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense_C352 p slot) (which_C352 p slot bin) perm)
noncomputable abbrev G_C352 := (output e (dense_C352 p slot) (which_C352 p slot bin) perm (orient_C352 p slot positive) first q).layout
variable (oldSite : (dense_C352 p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G_C352 perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G_C352 perm e p slot bin positive first q).Site → ℕ)









/-- The numerical room shared by the main seed packet emitter and the independent
hook suffix. The latter's clipped ordinal can reach the entire original bin count. -/
noncomputable def sourceRoom (e : PaidIdentity K D m) (first : Fin D × Bool) (M B : ℕ) : ℕ :=
  BankJoint.addressCoefficient e first*(BankCharges.bound e*M+M+1)+B

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenVirtualSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D s ne np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s ne np C d k w σ) (literal : Bool → σ)

/-- The virtual fields use only the successor's actual endpoint pins and two shared literal pins. -/
noncomputable def literalFields : Fields s ne np s d d w σ where
  sites := F.sites
  cells := F.sites
  owner r j := literal ((numberWords d).symm (F.sites r) j)
  ptr := F.ptr
  edgeWidth := F.edgeWidth
  auxWidth _ _ := literal false
  portWidth := F.portWidth

variable {P : Type*} {bits : P → ℕ} (N : Network D P bits) (siteID : N.Site ↪ Fin s)
  (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

end Packing.Inherited.Views

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit InheritedBank
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical

open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {ns : ℕ} (siteID : N.Site ↪ Fin ns)

variable {m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits)) (perm : Fin D → Equiv.Perm S)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ) (literal : Bool → σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old) (bin : p.layout.Edge → Option S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
noncomputable abbrev dense_C354 := densePack p slot
noncomputable abbrev which_C354 := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev priorID_C354 := CutCircuit.denseRows p.layout slot
noncomputable abbrev orient_C354 := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense_C354 p slot) (which_C354 p slot bin) perm)
noncomputable abbrev G_C354 := (output e (dense_C354 p slot) (which_C354 p slot bin) perm (orient_C354 p slot positive) first q).layout
variable (oldSite : (dense_C354 p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)








end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedScaleData
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamScales
open TeamSiteConsistency TeamSiteEvents
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

variable {pc reg args routines m g teams other n w e : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg args routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
variable (geo : Scale (machine P lib mark) pc reg args α ξ teams n other w e)

/-- The actual parser header pins the logical block, burst and team cutoff to their
paper values. Its free portion follows the real trusted-clock executable prefix. -/
noncomputable def scaleData (pub : Fin (other+1) → Fin args → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib mark) α args reg teams w n) → Bool) :
    SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n) :=
  ⟨pub,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨TeamScales.width n (1/2),geo.baseline.capWord⟩,regs,advice,free⟩

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRealizedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual gate and guess size of the concrete calibrated machine, including
subdivision, all selected source frames, terminal motion and the repeated grid
initializer. The schedule chooses all these gate lists before the child's
field tables and before any histogram word is supplied. -/
def WithinHistoryBudget {P : Type} [Fintype P] (bits : P → ℕ) {r n start T : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (base Q : ℕ)
    (R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n)) : Prop :=
  ∀ {σ : Type} [Fintype σ]
    (f : Frame σ (Boundary.Pins S start (boundaryShape S start) (60*logWidth r n) 0)), f.size≤2 →
    ((Q*(compile R.machine.steps T le_rfl (repeatLeaf (fan S) f T)).size+
      Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => 60*logWidth r n)) T) : ℕ) : ℝ) <
      r*(n:ℝ)^(92/100:ℝ)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedPrivateFieldRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Public outer port capacity, growing by precisely the inner copy fan at each level. -/
def portCapacity (base : ℕ) : ℕ → ℕ
  | 0 => base
  | t+1 => Parallel.nestedCapacity S.fanIn (portCapacity base t) S.rounds

/-- Public outer ports obtained by flattening the genuine nested-copy names. -/
def privatePorts {P : Type} {np : ℕ} (leaf : P ↪ Fin np) :
    (t : ℕ) → Port (fan S) P t ↪ Fin (portCapacity S np t)
  | 0 => leaf
  | t+1 => Flat.portRows S.rounds (Parallel.nestedPorts S.fanIn (privatePorts leaf t) S.rounds)

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkHorizon
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing PublicCapacity EnrichedOuter InheritedBank TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T w : ℕ}

/-- The site identifiers needed by the inherited-width compiler. They depend solely on
the public schedule and its allocated rectangles. -/
structure WidthRanges (S : SiteSchedule e) (start T w : ℕ) : Prop where
  initial : ∀ t, t<T → (before S start t 0).sites ≤ 2^w
  successor : ∀ t, t<T → ∀ i : Fin S.rounds, (before S start t (i.val+1)).sites ≤ 2^w

/-- The selected site directory has one slot for each template birth at each actual seed.
The seed cardinality here is the cardinality of the source node's literal index type. -/
theorem width_rectangle (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T) (i : Fin S.rounds) :
    (before S start t (i.val+1)).sites = siteCapacity e (S.fanIn*(before S start t i.val).sites)
      (Fintype.card (PublicDenseReceipt.Seed (S.source.pattern i).bins
        (S.source.asPath.depth S.last (S.high (offset S start t)) (i.val+1)))) := by
  change _ = siteCapacity e _ (S.source.stageSeeds S.last (S.high (offset S start t)) i)
  rw [stageSeeds_offset S deep ht i,before_next]
  rfl

/-- Expanded budget at a partial internal depth, including the initial true subdivision. -/
noncomputable def widthBudget (B j : ℕ) : ℕ :=
  (1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^j*
    (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenEdgeRectangle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Shortening Shortening.StaticRows Packing EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T)

include deep ht in
/-- The saved cable rectangle contains exactly the statically allocated retained and seed slots. -/
theorem tapeEdgeRectangle (i : Fin S.rounds) :
    (before S start t (i.val+1)).edges = edgeCapacity e (S.fanIn*(before S start t i.val).edges)
      (Fintype.card (PublicDenseReceipt.Seed (S.source.pattern i).bins
        (S.source.asPath.depth S.last (S.high (offset S start t)) (i.val+1)))) := by
  change _ = edgeCapacity e _ (S.source.stageSeeds S.last (S.high (offset S start t)) i)
  rw [stageSeeds_offset S deep ht i,before_next]
  rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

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




/-- Displacement of one of the outer node's input bundles, obtained from its
successive digits in the actual allocated inner rectangles. -/
noncomputable def compiledOffset (S : Normalized.SiteSchedule e) (start t : ℕ) (i : Fin (fan S)) :=
  flatOffset (fun j (a : Fin S.fanIn) => a.val*(SelectedSchedule.before S start t j).sites) S.rounds i

section Grid

variable {tiles : ℕ} {portWidth : Fin tiles → ℕ}
variable (compiled : SelectedSchedule.Compiled portWidth deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := portWidth)
  (shape := SelectedSchedule.boundaryShape S start) (w := w) budget) 0)
variable (order : ∀ p : Fin tiles, (bottom.val.rows.site (bottom.val.pack.layout.attach p)).val = p.val)
include order

end Grid
end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveHeaderSyntax
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM Cube.Physical Cube.DeclarationBits

/-- The three fields after the positive tag. The cube declaration uses only its
actual upper-triangle spelling. The final bank has one word per team and tally coordinate. -/
@[ext] structure PositiveFields (reserve axes groups cap teams dim tally : ℕ) where
  /-- Padded profile bank read by the geometry guard. -/
  profile : Fin reserve → Bool
  /-- Raw coordinate and all compact row declarations, before semantic checks. -/
  cube : Broadcast axes groups cap
  /-- All transmitted little-endian subtotal bits in row-major order. -/
  subtotals : Fin (teams*dim*tally) → Bool

namespace PositiveFields

variable {reserve axes groups cap teams dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Full positive-header length including its single branch bit. -/
def width (reserve axes groups cap teams dim tally : ℕ) :=
  1+reserve+Cube.DeclarationBits.length axes groups cap+teams*dim*tally

/-- Raw input bits of this header, before evaluating any guessed field. -/
def bits (p : Fields) : List Bool :=
  true :: (List.ofFn p.profile ++ (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals))

def listWord {width : ℕ} (xs : List Bool) (h : xs.length = width) (j : Fin width) : Bool :=
  xs[j.val]'(j.isLt.trans_eq h.symm)

end PositiveFields
end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNativePort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch TeamContraction Packing Shortening Shortening.PublicCapacity
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ}

/-- The original finite array has one grouped port per tile of the selected cover. -/
theorem seedPortCount (d : ℕ) : GridHosts.tileCount (Fintype.card (Cube D)) d = CoverScale.sites (Cube D) (d+1) := by
  simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenOldFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.OldFields

open Crossing Shortening DirectoryCircuit ParseBatchSort CellAddressCircuit VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {D m rows sites np b w : ℕ} {σ : Type*} [Fintype σ]
    (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)

/-- Source pins followed by the masked old width fields and the two shared literal values. -/
abbrev Pin (σ : Type*) (rows w : ℕ) := σ ⊕ ((Fin rows × Fin w) ⊕ Bool)

def expr : ((Fin rows × Fin w) ⊕ Bool) → StatementCircuit.Expr σ
  | .inl (i,j) => .and (.input (col.occupied i)) (.input (pop.width i j))
  | .inr b => .const b

/-- All live old widths and the two shared literal wires on the same original assignment. -/
noncomputable def frame : Frame σ (Pin σ rows w) :=
  ((Frame.initial id).step (expr pop col)).withInput

variable (fit : sites ≤ 2^w) (host width : Fin np → ℕ)

/-- Endpoint pointers are the actual selected parallel positions. The masked
widths and the grouped external headers use the same common pins. -/
noncomputable def fields : Fields sites rows np 1 w 0 w (Pin σ rows w) where
  sites := Fin.castLEEmb fit
  cells := Fin.castLEEmb (by decide)
  owner _ _ := .inr (.inr false)
  ptr
    | .inl (.inl r),j => .inl (col.endpoint r true j)
    | .inl (.inr r),j => .inl (col.endpoint r false j)
    | .inr r,j => .inr (.inr ((host r).testBit (w-1-j.val)))
  edgeWidth r j := .inr (.inl (r,j))
  auxWidth _ _ := .inr (.inr false)
  portWidth r j := .inr (.inr ((width r).testBit (w-1-j.val)))

variable [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A] {bits : P → ℕ} {n : ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (positive : p.layout.Edge → Bool) (code : A ↪ Fin (2^b)) (seed : A ≃ Fin n)
    (site : p.layout.Site ↪ Fin sites) (slot : p.layout.Edge ↪ Fin rows) (port : P ↪ Fin np)
    (dummy : Fin (StaticRows.edgeCapacity e rows n) → StaticRows.SiteShape e (densePack p slot) A)

end Packing.Inherited.FrozenTape.OldFields

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeSelectedRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical Filter

/-- Source quantities available before selecting a terminal history. The two
rounded widths are computed by `selected` and never supplied independently. -/
structure Sizes where
  /-- End of the real geometry output. -/
  base : ℕ
  /-- Coordinate alphabet. -/
  symbols : ℕ
  /-- Complete exterior volume allowance, namely the number of teams times the exterior capacity. -/
  traffic : ℕ
  /-- Length-only final cell slots. -/
  cells : ℕ
  /-- Length-only final cable slots. -/
  cables : ℕ
  /-- Emitted literal and shared-row capacity. -/
  maxRows : ℕ
  /-- Actual number of teams. -/
  teams : ℕ
  /-- Host-bank stride. -/
  cellStride : ℕ
  /-- Length-only profile prefix. -/
  profile : ℕ

/-- The exact allocation with the paper's ceiling and its true declaration cap. -/
noncomputable def Sizes.selected (p : Sizes) (n b h K s : ℕ) : Layout :=
  let B := blocksFor (p.traffic:ℝ) (h*b) (p.symbols^(n+1))
  let H := (⟨p.base,p.symbols,n+1,B,p.profile,declarationCap n p.symbols B b h s⟩ :
    CubeHeaderInstall.Inputs)
  ⟨H,n,b,h,K,s,p.cells,p.cables,p.maxRows,p.teams,p.cellStride⟩

/-- A single upper envelope on the eight primitive size numbers of the allocation. -/
def Sizes.Le (p : Sizes) (z : ℕ) : Prop :=
  p.base≤z ∧ p.symbols≤z ∧ p.traffic≤z ∧ p.cells≤z ∧ p.cables≤z ∧ p.maxRows≤z ∧
    p.teams≤z ∧ p.cellStride≤z

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCubeSelectedWorkspace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open GeometryAdvice

/-- Primitive arrays of the concrete arena. The native router has one possible
row per candidate and one per strict symbol pair. The cell stride covers all
supplied bits, the report interval and the opaque descriptions. -/
def selectedSizes (base symbols traffic cells cables candidates teams r n profile : ℕ) : Sizes :=
  ⟨base,symbols,traffic,cells,cables,candidates+symbols.choose 2,teams,3*(r*n)^2+1,profile⟩

end RoutingISA.CubeArena

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryPaidBoxShape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- Exact two possible shapes of an erased public slot. -/
def Known (tables : List (List Factor)) : Prop :=
  tables=[] ∨ ∃ (a : Fin e.count) (v : (e.net a).Site), tables=[[PaidBox.tableFactor e number a v]]

end Packing.Inherited.BoxRoster

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    (start : ℕ) (number : e.Entry → ℕ)

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {start T : ℕ} (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeGeometryWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Epoch Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open SelectedSchedule EnrichedOuter VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

/-- The outcome of lowering, ceiling-padding, evaluating and writing one
specific geometry frame. The word width is the width used by the native
interpreter, including both sorted original-bundle banks when present. -/
def NativeGeometryReceipt {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P]
    {o active field : ℕ} (U degree n r w teams tiles origins : ℕ)
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin field)) (x : X → Bool) : Prop :=
  let reserve := SeedPlan.profileReserve r n
  let table := geometryTable history order fit output x
  let ceiling := geometryGateCeiling U degree r n
  let bits := packetWords ceiling reserve o field*w
  table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
    (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks origins teams tiles:ℕ) <
      (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
    GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ)

/-- The schedule supplies this numerical bound for every finite DAG on this
particular length, teams, original sites, and physical word width. -/
def NativeGeometryWindow (U degree n r w teams tiles origins rows : ℕ) : Prop :=
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o mult : ℕ}
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin w)) (x : X → Bool),
    1 ≤ w → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
    history.size+output.size+o*w ≤ mult*history.size+U*rows*(logWidth r n)^degree →
    NativeGeometryReceipt U degree n r w teams tiles origins history order fit output x

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a x E dlog Q A B j : ℕ} {scale : EpochScales S a x}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChargedSignedPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover VPVNP BurstRAM VerifierNetwork Packing ExternalSew TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction TeamContraction.ProcessorSlots JointHeader RoutingISA GeometryAdvice GeometryAdviceRate
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

/-- Literal separation, allocation and branch time for a specified raw gate
count, padded size and word interface on the fixed signed site. -/
def SignedTableStartupAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor n raw gates ceiling o field desc : ℕ) : Prop :=
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n
      let ξ := (s.τ:ℝ)/5
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let cap := declarationCap cube.pred (alphabet s.α n)
        (blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b) ((alphabet s.α n)^(cube.pred+1))) cube.b cube.h cube.width
      let input := adv (adviceScale b.σ b.ρ n)
      let first := freeStartWith physical r 32 64 W n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (input+6)),
        reader.charge ≤ c*(input+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred (alphabet s.α n) cap (R+1) dim (b.physical.tally n)
        let arena : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let ell := stripeWidth (packetWords gates reserve o field*W) r
        let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
        let fresh := arena.next+7*dir.candidates
        raw ≤ ceiling ∧ gates = ceiling ∧ reader.packetBitCount ≤ r ∧ 0 < len ∧
          JointRoom dir first free (signedBootStripe first) (Allocation.stripe fresh reserve gates o field (lit/4) ell) ∧
          Allocation.stop fresh reserve gates o field W < 2^W ∧
          ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame : ℕ), f.Fits W frame →
            f.processors = r → f.teams = R+1 → f.link = TeamScales.link ξ (R+1) n →
            factor*(jointBudget (reader.packetAt loc).bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*lit)+1)+
              GeometryAdviceRate.ticks gates reserve o field W)) ≤ TeamScales.ticks ξ r n

/-- Every concrete evaluator receipt on this length supplies the matching
reader installation for the original output arity and descriptor address. -/
def SignedReaderInstallAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor degree U n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let W := b.physical.word n
  let reserve := SeedPlan.profileReserve r n
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field scanTeams scanSites scanEntries : ℕ}
    (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool), 1 ≤ field →
    NativeGeometryReceipt U degree n r W scanTeams scanSites scanEntries hist order fit emit x →
    ∀ desc : ℕ, let ceiling := geometryGateCeiling U degree r n
      let table := geometryTable hist order fit emit x
      SignedTableStartupAt (aux:=aux) (q:=q) cube b physical adv c k factor n
        table.size (table.reserve ceiling).size ceiling o field desc

end Diagonal

end BorderVNP
end Computability
end OAI

end


