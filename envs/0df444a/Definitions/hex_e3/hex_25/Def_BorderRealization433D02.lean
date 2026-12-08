-- Prove2me | Definitions.hex_e3.hex_25.Def_BorderRealization433D02
-- name    : BorderRealization433D02
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:22:45.193673+00:00
-- url     : https://prove2.me/theorems/e32589c8-87cb-5f4d-9b0b-e0f29ce8e663
-- title:
--   Numbered parse labels and physical path tallies
-- statement:
--   Reindexing maps turn parse labels and states into numbered data. The physical tally uses the edges, extra bits and owner of a path to record its contributions. The module also specifies the input words and readiness conditions for native calls. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CubePhysicalTally.lean

import Mathlib
import Definitions.hex_0a.hex_e8.Def_BorderRealization433D01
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
-- OAI.Computability.BorderVNP.ShortenNetworkSew
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {I : Type} [Fintype I] {free : P → ℕ} {join : I → ℕ}

variable {R : Type*} [CommSemiring R]

/-- The contraction of the actual glued network factors into the two
subcontractions conditional on a single assignment to all joined ports. -/
theorem value_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ s : Ports join, O.value outer (joinedPorts x s) * G.value inner s := by
  classical
  let block := fun (z : Ports join × (O.Assignment × G.Assignment)) =>
    (∏ v, O.read outer z.2.1 (joinedPorts x z.1) v) * ∏ v, G.read inner z.2.2 z.1 v
  calc
    _ = ∑ z, block z := by
      apply Fintype.sum_equiv (assignSplit O G) _ _
      intro a
      change (∏ v : O.Site ⊕ G.Site, (O.sew G).read (O.sewTables G outer inner) a x v) = _
      refine (Fintype.prod_sum_type (fun v : O.Site ⊕ G.Site =>
        (O.sew G).read (O.sewTables G outer inner) a x v)).trans ?_
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        apply congrArg (outer v _)
        funext p
        rcases p with ⟨p | i, h⟩ <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      simp only [block, Network.value, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingProfileValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {K : Type*}

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

section Tables

variable [CommMonoidWithZero K]

/-- A multiplicative map preserving zero sends every local profile entry to the profile
entry of the mapped tables. The selectors and their zero-one guards agree on both sides. -/
theorem map_tables {L : Type*} [CommMonoidWithZero L] (j : ℕ) (p : Fin A → ℕ)
    (first : P) (T : ∀ a, (N a).Tables K) (f : K →*₀ L)
    (site : (network N place hball j p).Site) (y x) :
    f (tables N place hball j p first T site y x) =
      tables N place hball j p first (fun a v z e => f (T a v z e)) site y x := by
  classical
  rcases site with ⟨⟩ | u | ⟨a, v⟩ <;> dsimp only [tables]
  · split <;> simp_all
  · split <;> simp_all
  · exact map_prod f _ _

end Tables

variable [CommSemiring K]
variable (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (x : Ports (fun u => j * bits u))

theorem localProduct (y : (network N place hball j p).Assignment) :
    (∏ site, (network N place hball j p).read (tables N place hball j p first T) y x site) =
      let u := assignmentEquiv N place hball j p y
      weight N p first T x u.1 u.2.1 u.2.2 := by
  classical
  let R := network N place hball j p
  let V := fun site : Unit ⊕ P ⊕ (Σ a, (N a).Site) => R.read (tables N place hball j p first T) y x site
  change ∏ site : Unit ⊕ P ⊕ (Σ a, (N a).Site), V site = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
  dsimp only [weight]
  congr 2
  apply Finset.prod_congr rfl
  intro a _
  rw [← Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (v : (N a).Site) (i : Fin (p a)) =>
    (N a).read (T a) ((assignmentEquiv N place hball j p y).2.2 a i)
      ((assignmentEquiv N place hball j p y).2.1 a i) v)]
  rfl

omit [Fintype P] in
theorem routed_iff (w : Fin j → Fin A) (hw : histogram w = p)
    (f : ∀ a, Fin (p a) → Ports bits) :
    (∀ u, terminalTest p ((broadcast (P := P) w) u) (fun a i => f a i u) (x u)) ↔
      f = fun a i => externalBlock x (slots w a hw i) := by
  constructor
  · intro h
    funext a i u
    obtain ⟨w', hwp, hc, hf⟩ := h u
    have hd := (decode_eq_some_iff ((broadcast (P := P) w) u) w).2 rfl
    have e := Option.some.inj (hc.symm.trans hd)
    subst w'
    exact hf a i
  · rintro rfl u
    exact ⟨w, hw, (decode_eq_some_iff _ _).2 rfl, fun _ _ => rfl⟩

open scoped Classical in
theorem sum_feeders (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∑ f : ∀ a, Fin (p a) → Ports bits, ∑ z : ∀ a, Fin (p a) → (N a).Assignment,
      weight N p first T x s f z) =
      (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
  classical
  cases hs : readSpokes first s with
  | none =>
    have hn : ¬ originTest first p s := by rintro ⟨w, h, _⟩; simp [hs] at h
    simp [weight, hn]
  | some w =>
    by_cases hw : histogram w = p
    · have ho : originTest first p s := ⟨w, hs, hw⟩
      have hb : s = broadcast w := (readSpokes_eq_some_iff first _ _).1 hs
      subst s
      simp only [weight, ho, ite_true, one_mul, Fintype.prod_ite_zero, Finset.prod_const_one,
        routed_iff p x w hw, Option.elim_some, bankContraction, hw, dite_true]
      simp [ite_mul, Finset.sum_ite_irrel]
    · have hn : ¬ originTest first p s := by
        rintro ⟨w', hd, hwp⟩
        exact hw ((Option.some.inj (hs.symm.trans hd)) ▸ hwp)
      simp [weight, hn, bankContraction, hw]

/-- The physical histogram network computes the sum of the tensor products
of the original network values, over exactly the words of the specified
profile. Both the selector and internal bank assignments are summed in
`Network.value`. -/
theorem network_value :
    (network N place hball j p).value (tables N place hball j p first T) x =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, (N (w i)).value (T (w i)) (externalBlock x i) := by
  classical
  unfold Network.value
  calc
    _ = ∑ y, weight N p first T x y.1 y.2.1 y.2.2 :=
      Fintype.sum_equiv (assignmentEquiv N place hball j p) _ _ (localProduct N place hball p first T x)
    _ = ∑ s, (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      exact sum_feeders N p first T x s
    _ = _ := profileContraction first p (externalBlock x) _

end Crossing.Profile

end BorderVNP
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

theorem installStacks_eq {ports : K → L} (hp : Function.Injective ports) (base : Stacks L)
    (small : Stacks K) (he : ∀ k, base (ports k) = small k) :
    installStacks ports base small = base := by
  funext l
  by_cases hm : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := hm
    rw [installStacks_at hp, he]
  · exact installStacks_outside _ _ (not_exists.mp hm)

variable [DecidableEq K] [DecidableEq L]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.StructuredStackClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K Q : Type*} [DecidableEq K] {code : StackCode K Q}

/-- The normal stop budget of a deterministic prefix is added to the budget at its exit. -/
theorem StackRuns.stopsWithin_iff {n q s u v} (h : StackRuns code n q s u v) (fuel : ℕ) :
    StopsWithin code (fuel+n) q s ↔ StopsWithin code fuel u v := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [StopsWithin]

end RAMTape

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

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

theorem runs_ofStackCode [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) (base : Stacks L)
    {t : ℕ} {s u : Stacks K} (h : StackRuns src t entry s exit u) :
    (ofStackCode src ports entry normal).Runs t (installStacks ports base s) (installStacks ports base u) := by
  let labels (q : Q) : Option Q := if normal q then none else some q
  let target := (ofStackCode src ports entry normal).body.standalone
  have hc (q : Q) (hn : (src q).returns = false) : target (labels q) = (src q).rename ports labels := by
    have hq : normal q = false := by
      cases h : normal q with
      | false => rfl
      | true => exact Bool.noConfusion ((hs q h).symm.trans hn)
    simp [target, labels, ofStackCode, ofRoutine, Routine.standalone, Routine.close, hq]
  have lifted := h.lift ports hp labels base hc
  simp only [labels, he, hx, Bool.false_eq_true, ite_false, ite_true] at lifted
  exact lifted

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

end ISA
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

theorem popLoop_false_continue (hstack : s k = false :: tail) (hrep : repeatOn false = true)
    (hbody : low.Runs n (Function.update s k tail) mid)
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

theorem clear_runs (k : K) (s : Stacks K) :
    (clear k).Runs ((s k).length + 1) s (Function.update s k []) := by
  generalize h : s k = bits
  induction bits generalizing s with
  | nil =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun b => b.map fun _ => ()) from rfl)
    rw [h] at step
    exact .cons step (.nil ..)
  | cons b bs ih =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun x => x.map fun _ => ()) from rfl)
    rw [h] at step
    have run := ih (Function.update s k bs) (Function.update_self ..)
    rw [Function.update_idem] at run
    exact .cons step run

end SliceArithmetic.CallClear

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenNetworkBundle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

namespace Bundle

variable {S : Finset N.Edge} {w : ℕ} (b : Bundle N S w)

/-- Reading the common ordinal at a terminal retrieves the correctly oriented old slot. -/
theorem gather_order (s : Ports (N.cutWidths S)) (e : ↥S) (k : Fin (N.width e.val))
    (side : Bool) :
    b.gather s (b.axis e, side) (b.order (b.axis e) ⟨⟨e, rfl⟩, k⟩) =
      if b.positive e = side then s (.inl e) k else s (.inr e) k := by
  let t : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) := ⟨⟨e,rfl⟩, k⟩
  let read := fun z : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) =>
    let loc := b.locatePart (b.axis e, side) z
    s loc.1.val loc.2
  change read ((b.order (b.axis e)).symm ((b.order (b.axis e)) t)) = _
  refine (congrArg read ((b.order (b.axis e)).symm_apply_apply t)).trans ?_
  let readSlot := fun z : Σ q : {q : N.CutPorts S // b.terminal q = (b.axis e, side)},
        Fin (N.cutWidths S q.val) => s z.1.val z.2
  by_cases hs : b.positive e = side
  · rw [ite_eq_left hs]
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inl e, Prod.ext rfl hs⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc
  · rw [ite_eq_right hs]
    have hn : (!b.positive e) = side := by cases he : b.positive e <;> cases side <;> simp_all
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inr e, Prod.ext rfl hn⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc

/-- Equality of the gathered antipodal words tests exactly the joint equality
on all cut ends, irrespective of the orientation of their intervals. -/
theorem cutEquality_gather {K : Type*} [Field K] (s : Ports (N.cutWidths S)) :
    N.cutEquality S s = antipodalTensor K D w (b.gather s) := by
  have hiff : ((fun e : ↥S => s (.inl e)) = fun e : ↥S => s (.inr e)) ↔
      ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true) := by
    constructor
    · intro h i
      funext k
      obtain ⟨⟨⟨e, he⟩, t⟩, rfl⟩ := (b.order i).surjective k
      subst i
      have hbit := congrFun (congrFun h e) t
      simp only [gather_order]
      cases b.positive e
      · simpa using hbit
      · simpa using hbit.symm
    · intro h
      funext e k
      have hbit := congrFun (h (b.axis e)) (b.order (b.axis e) ⟨⟨e,rfl⟩, k⟩)
      have eq := (b.gather_order s e k false).symm.trans
        (hbit.trans (b.gather_order s e k true))
      cases he : b.positive e
      · simpa [he] using eq
      · simpa [he] using eq.symm
  unfold Network.cutEquality antipodalTensor
  by_cases h : ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

end Bundle

end Shortening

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

/-- Splitting the bands preserves contraction against every external assignment. -/
theorem value_bands {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits) :
    (N.bands label).value (N.bandTables label table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.bandAssignments label) _ _ fun _ => rfl

end Crossing.Network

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

/-- Relabel a finite-control machine with all instructions preserved,
including both targets of each binary choice. -/
theorem stopsWithin_lift {K L Q R : Type*} [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {target : StackCode L R} (ports : K → L)
    (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels)
    (n : ℕ) (q : Q) (s : Stacks K) :
    StopsWithin target n (labels q) (installStacks ports base s) ↔ StopsWithin src n q s := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    rw [StopsWithin, hc, StopsWithin]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih]

namespace StackCompiler

open UniversalMachine BurstRAM

variable {K Q : Type*} [Fintype K] [DecidableEq K]

variable [Fintype Q]

end StackCompiler
end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenAddressPartition
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A]

namespace AddressPartition

variable (t : AddressPartition N A)

/-- The joint wire tensor is exactly the product of the wire equalities at the seeds. -/
theorem equality_product {R : Type*} [CommSemiring R] (s : Ports (N.cutWidths t.selected)) :
    N.cutEquality t.selected s = ∏ a, (N.cutEquality (t.part a) (t.inputs s a) : R) := by
  unfold Network.cutEquality
  rw [Fintype.prod_boole]
  have he : ((fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)) ↔
      ∀ a, (fun e : ↥(t.part a) => t.inputs s a (.inl e)) = fun e => t.inputs s a (.inr e) := by
    constructor
    · intro h a; funext e; exact congrFun h (t.includeEdge a e)
    · intro h; funext e
      obtain ⟨⟨a,u⟩, rfl⟩ := t.edgeIndex.surjective e
      exact congrFun (h a) u
  by_cases h : (fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))

variable {R : Type*} [CommSemiring R]

/-- Actual independent assignments at each seed factor the tensor of their parallel union. -/
theorem parallel_value (table : ∀ a, (G a).Tables R) (s : Ports (N.cutWidths t.selected)) :
    (t.parallel G).value (t.parallelTables G table) s =
      ∏ a, (G a).value (table a) (t.inputs s a) := by
  let e : (t.parallel G).Assignment ≃ ∀ a, (G a).Assignment :=
    Equiv.piCurry fun a (c : (G a).Edge) => Fin ((G a).width c) → Bool
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro z
  refine (Fintype.prod_sigma (fun v : Σ a, (G a).Site =>
    (t.parallel G).read (t.parallelTables G table) z s v)).trans ?_
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (table a v _)
  funext q
  rcases q with ⟨q | q, h⟩ <;> rfl

end AddressPartition
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueParseReindex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar

variable {V W H J : Type*}

/-- Relabel the variables of a degree-component monomial without changing its degree. -/
noncomputable def degreeEquiv (e : V ≃ W) (d : ℕ) : DegreeMonomial V d ≃ DegreeMonomial W d :=
  (Finsupp.equivCongrLeft e).subtypeEquiv fun a => by
    change a.degree = d ↔ (Finsupp.equivCongrLeft e a).degree = d
    rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- The underlying exponent vector is transported by the same variable map. -/
theorem degreeEquiv_val (e : V ≃ W) {d : ℕ} (μ : DegreeMonomial V d) :
    (degreeEquiv e d μ).val = μ.val.mapDomain e := Finsupp.equivMapDomain_eq_mapDomain e μ.val

/-- Renaming a formal polynomial transports every full degree-component coefficient. -/
theorem coefficient_reindex {K : Type*} [CommSemiring K] (e : V ≃ W) {d : ℕ}
    (P : MvPolynomial V K) (μ : DegreeMonomial V d) :
    (rename e P).coeff (degreeEquiv e d μ).val = P.coeff μ.val := by
  rw [degreeEquiv_val, coeff_rename_mapDomain e e.injective]

/-- Relabel a terminal's variable and state, and the three states of a binary production.
The degree layer and ordered split index are fixed. -/
def labelEquiv (e : V ≃ W) (h : H ≃ J) (n : ℕ) :
    GrammarLabel V H n ≃ GrammarLabel W J n :=
  (h.prodCongr e).sumCongr (Equiv.sigmaCongrRight fun d =>
    h.prodCongr ((Equiv.refl (Fin d.val)).prodCongr (h.prodCongr h)))

variable [Fintype V] [Fintype W] [Fintype H] [Fintype J]

/-- The layer polynomial of the universal grammar is equivariant in the variables and states.
Its coefficient ring is renamed by the induced equivalence of grammar labels. -/
theorem eval_reindex (e : V ≃ W) (h : H ≃ J) {n : ℕ} (d : Fin n) (i : H) :
    (universalGrammar W J n).eval d (h i) = rename e
      (map (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).eval d i)) := by
  have ht (i : H) (v : V) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).terminal i v) =
      (universalGrammar W J n).terminal (h i) (e v) := rename_X _ _
  have hb (d : Fin n) (i : H) (b : Fin d.val) (j k : H) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).binary d i b j k) =
      (universalGrammar W J n).binary d (h i) b (h j) (h k) := rename_X _ _
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing i with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [(universalGrammar W J n).eval_terminal hd, (universalGrammar V H n).eval_terminal hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, rename_C, rename_X, ht]
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    · rw [(universalGrammar W J n).eval_binary hd, (universalGrammar V H n).eval_binary hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, rename_C, hb]
      symm
      apply Finset.sum_congr rfl
      intro b _
      apply Fintype.sum_equiv h
      intro j
      apply Fintype.sum_equiv h
      intro k
      rw [← ih (leftDegree d b) (leftDegree_lt d b) j, ← ih (rightDegree d b) (rightDegree_lt d b) k]

/-- The state cast preserves the numerical index of every shared-circuit grammar state. -/
def stateEquiv (e : V ≃ W) (s : ℕ) : State V s ≃ State W s :=
  finCongr (by rw [Fintype.card_congr e])

/-- The state read by the universal coefficient table is preserved. -/
theorem stateEquiv_zero (e : V ≃ W) (s : ℕ) : stateEquiv e s 0 = 0 := rfl

/-- Transport the full degree-component table between any two enumerations of the input
variables, preserving each coefficient as a formal integer polynomial in the production labels. -/
theorem table_reindex (e : V ≃ W) (k s : ℕ) (μ : DegreeMonomial V (k + 1)) :
    table W k s (degreeEquiv e (k + 1) μ) =
      rename (labelEquiv e (stateEquiv e s) (k + 1)) (table V k s μ) := by
  unfold table coordinate
  rw [← stateEquiv_zero e s, eval_reindex e (stateEquiv e s), coefficient_reindex, coeff_map]
  rfl

/-- Carry production labels to the precise numbered chart coordinates used in §9. -/
noncomputable def numberedLabelEquiv {v : ℕ} (e : V ≃ Fin v) (k s : ℕ) :
    GrammarLabel V (State V s) (k + 1) ≃ Fin (Branch.parameterCount v k s) :=
  (labelEquiv e (stateEquiv e s) (k + 1)).trans (Fintype.equivFin _)

/-- The branch's numbered coefficient map is the label renaming of the unnumbered
integral parse table, after extension of its coefficients to the selected field. -/
theorem numberedTable_reindex (K : Type*) [Field K] {v : ℕ} (e : V ≃ Fin v)
    (k s : ℕ) (μ : DegreeMonomial V (k+1)) :
    Branch.numberedTable K v k s (degreeEquiv e (k+1) μ) =
      rename (numberedLabelEquiv e k s) (map (Int.castRingHom K) (table V k s μ)) := by
  rw [Branch.numberedTable, table_reindex e, map_rename, rename_rename]
  rfl

end ParseTable

end BorderVNP
end Computability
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

/-- Signed counts are preserved by relabeling the registers and finite control. -/
theorem paths_lift {src : StackCode K Q} {target : StackCode L R} {neg : Q → Bool} {neg' : R → Bool}
    (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (hs : ∀ q, neg' (labels q) = neg q)
    (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths target neg' t (labels q) (installStacks ports base s) = TeamStack.paths src neg t q s := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih =>
    rw [TeamStack.paths, hc, TeamStack.paths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih, hs]

/-- Deterministic preparatory steps preserve the entire signed count at the remaining clock. -/
theorem runs_paths {src : StackCode K Q} {t q s q' s'} (run : StackRuns src t q s q' s')
    (neg : Q → Bool) (fuel : ℕ) :
    TeamStack.paths src neg (fuel+t) q s = TeamStack.paths src neg fuel q' s' := by
  induction run with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [TeamStack.paths]

end TeamGuard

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

theorem seek_run (f : Flags) (s a : List Bool) (k : ℕ) (v : List Bool) :
    ∃ t ≤ 3*k+1, StackRuns code t (f,.seek) (bank (List.replicate k true ++ false :: s) v a)
      (f,.pick) (bank s (v.drop k) ((v.take k).reverse ++ a)) := by
  induction k generalizing v a with
  | zero =>
    refine ⟨1, by omega, ?_⟩
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.take_zero, List.reverse_nil]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases v with
    | nil =>
      obtain ⟨t, ht, h⟩ := ih a []
      refine ⟨t+1+1, by omega, ?_⟩
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      simpa using h
    | cons x v =>
      obtain ⟨t, ht, h⟩ := ih (x::a) v
      refine ⟨t+1+1+1, by omega, ?_⟩
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
      simpa using h

theorem restore_run (f : Flags) (s : List Bool) (b : Bool) (a v : List Bool) :
    StackRuns code (2*a.length+1) (f,.restore b) (bank s v a)
      (f,.emit b) (bank s (a.reverse ++ v) []) := by
  induction a generalizing v with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, List.reverse_nil, List.nil_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..
  | cons x a ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*a.length+2+1=(2*a.length+1)+1+1 by omega]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    simpa using ih (x::v)

theorem pick_run (f : Flags) (s a v : List Bool) :
    ∃ t ≤ 2, StackRuns code t (f,.pick) (bank s v a) (f,.restore (v.head?.getD false)) (bank s v a) := by
  cases v with
  | nil => refine ⟨1, by decide, ?_⟩; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte]); exact .nil ..
  | cons b v => refine ⟨2, by decide, ?_⟩; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte]); ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte]); exact .nil ..

/-- A read copies the selected bit and leaves all earlier bits at their original addresses
under the new top. Out-of-range reads copy a zero. -/
theorem read_run (f : Flags) (s v : List Bool) (k : ℕ) :
    ∃ t ≤ 5*k+8, StackRuns code t (f,.fetch) (bank ((Op.read k).bits ++ s) v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by
  obtain ⟨t, ht, h⟩ := seek_run f s [] k v
  rw [List.append_nil] at h
  obtain ⟨u, hu, hp⟩ := pick_run f s (v.take k).reverse (v.drop k)
  have r := restore_run f s ((v.drop k).head?.getD false) (v.take k).reverse (v.drop k)
  rw [List.length_reverse, List.reverse_reverse, List.take_append_drop] at r
  have emit : StackRuns code 1 (f,.emit ((v.drop k).head?.getD false)) (bank s v [])
      (f,.fetch) (bank s (((v.drop k).head?.getD false) :: v) []) := by ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte]); exact .nil ..
  have all := (((h.trans hp).trans r).trans emit)
  have hk : (v.take k).length ≤ k := by simp
  refine ⟨t+u+(2*(v.take k).length+1)+1+1+1+1, ?_, ?_⟩
  · exact show t+u+(2*(v.take k).length+1)+1+1+1+1 ≤ 5*k+8 by omega
  simp [Op.bits]
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
  ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
  simpa using all

theorem deterministic_run (o : Op) (ho : o ≠ .guess) (f : Flags) (s v : List Bool) :
    ∃ t ≤ o.ticks, StackRuns code t (f,.fetch) (bank (o.bits ++ s) v [])
      ((o.effect f v false).1,.fetch) (bank s (o.effect f v false).2 []) := by
  cases o with
  | guess => exact (ho rfl).elim
  | read k => exact read_run f s v k
  | literal b =>
    refine ⟨3, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 3 ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..
  | nand =>
    refine ⟨7, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 7 ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..
  | guard | sign =>
    refine ⟨6, le_rfl, ?_⟩
    simp only [Op.bits, List.cons_append, List.nil_append, Op.effect]
    iterate 6 ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
    exact .nil ..

theorem guess_decode (f : Flags) (s v : List Bool) :
    StackRuns code 2 (f,.fetch) (bank (Op.guess.bits ++ s) v []) (f,.choose) (bank s v []) := by
  simp only [Op.bits, List.cons_append, List.nil_append]
  iterate 2 ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [bank, List.head?_cons, List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_some, Option.elim_none, Option.getD_some, Option.getD_none, decode, Bool.false_eq_true, ite_false, ite_true, setStream, setScratch, setValues, ↓reduceIte])
  exact .nil ..

theorem value_deterministic {o : Op} (h : o ≠ .guess) (ops : List Op)
    (f : Flags) (v : List Bool) :
    value (o :: ops) f v = value ops (o.effect f v false).1 (o.effect f v false).2 := by
  cases o <;> first | rfl | exact (h rfl).elim

/-- On every initial value stack every branch of the actual finite machine stops at this
clock and its signed sum is exactly the instruction-stream semantics. -/
theorem execute (ops : List Op) (f : Flags) (v : List Bool) (t : ℕ) (ht : budget ops ≤ t) :
    StopsWithin code t (f,.fetch) (bank (stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (stream ops) v []) = value ops f v := by
  induction ops generalizing f v t with
  | nil =>
    have h : 2 ≤ t := ht
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 2 l]
    simp only [stream, List.flatMap_nil, StopsWithin, code, bank, TeamStack.paths,
      List.head?_nil, Option.elim_none, negative, value, true_and]
  | cons o ops ih =>
    have h : o.ticks + budget ops ≤ t := by simpa [budget, Nat.add_assoc] using ht
    change StopsWithin code t (f,.fetch) (bank (o.bits ++ stream ops) v []) ∧
      TeamStack.paths code negative t (f,.fetch) (bank (o.bits ++ stream ops) v []) = _
    by_cases hg : o = .guess
    · subst o
      change 4 + budget ops ≤ t at h
      obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ t by omega)
      have hb : budget ops ≤ l := by omega
      have hlo := ih f (false::v) l hb
      have hhi := ih f (true::v) l hb
      have hd := guess_decode f (stream ops) v
      rw [show t = (l+1+1)+2 by omega, hd.stopsWithin_iff, TeamGuard.runs_paths hd negative]
      simp only [StopsWithin, code, TeamStack.paths, setValues, bank, value]
      exact ⟨⟨hlo.1, hhi.1⟩, congrArg₂ (·+·) hlo.2 hhi.2⟩
    · obtain ⟨d, hd, run⟩ := deterministic_run o hg f (stream ops) v
      have he : t = t-d+d := by omega
      rw [he, run.stopsWithin_iff, TeamGuard.runs_paths run negative, value_deterministic hg]
      exact ih _ _ _ (by omega)

end CellMacro

end BorderVNP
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

variable {Q : Type*} {d : ℕ}

theorem heads_update (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    heads (updateLane cmd t i) = Function.update (heads t) i ((cmd.apply t i).head) := by
  funext j
  by_cases h : j = i <;> simp [h, updateLane, heads]

theorem bank_stay (cmd : Command Q d) (t : Fin d → Track) (i : Fin d)
    (h : cmd.direction i = none) : bank (updateLane cmd t i) = bank t := by
  funext j
  obtain ⟨j, side⟩ := j
  by_cases hj : j = i <;> cases side <;> simp [bank, updateLane, hj, Command.apply, h, Track.move]

theorem bank_move (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) (side : Bool)
    (h : cmd.direction i = some side) :
    Function.update (Function.update (bank t) (i, !side) (cmd.write i :: bank t (i, !side)))
      (i, side) ((bank t (i, side)).tail) = bank (updateLane cmd t i) := by
  funext j
  obtain ⟨j, k⟩ := j
  by_cases hj : j = i <;> cases side <;> cases k <;>
    simp [Function.update, bank, updateLane, hj, Command.apply, h, Track.move]

theorem sweep_lane (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    StackRuns (code P) 2 (.sweep cmd i.castSucc (heads t)) (bank t)
      (.sweep cmd i.succ (heads (updateLane cmd t i))) (bank (updateLane cmd t i)) := by
  cases h : cmd.direction i with
  | none =>
    have step : code P (.sweep cmd i.castSucc (heads t)) = .goto (.stay cmd i (heads t)) := by
      simp [code, i.isLt, h]
    rw [bank_stay cmd t i h, heads_update]
    simp only [Command.apply, h, Track.move]
    exact .cons (.goto step) (.cons (.goto rfl) (.nil ..))
  | some side =>
    have step : code P (.sweep cmd i.castSucc (heads t)) =
        .push (i, !side) (cmd.write i) (.popSide cmd i side (heads t)) := by simp [code, i.isLt, h]
    have hdiff : (i, side) ≠ (i, !side) := by cases side <;> simp
    rw [heads_update, ← bank_move cmd t i side h]
    have hhead : (cmd.apply t i).head = (bank t (i, side)).head?.getD false := by
      cases side <;> simp [Command.apply, h, Track.move, bank]
    rw [hhead]
    refine .cons (.push step) (.cons (.pop rfl) ?_)
    rw [Function.update_of_ne hdiff]
    exact .nil ..

theorem partial_succ (cmd : Command Q d) (t : Fin d → Track) (i : Fin d) :
    partialTape cmd t (i.val + 1) = updateLane cmd (partialTape cmd t i.val) i := by
  funext j
  by_cases he : j = i
  · subst j
    simp [updateLane, partialTape, Command.apply]
  · have hn : j.val ≠ i.val := fun e => he (Fin.ext e)
    have hlt : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [partialTape, updateLane, he, hlt]

theorem sweep_suffix (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track)
    (remaining : ℕ) (i : Fin (d+1)) (h : i.val + remaining = d) :
    StackRuns (code P) (2 * remaining + 1) (.sweep cmd i (heads (partialTape cmd t i.val)))
      (bank (partialTape cmd t i.val)) (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  induction remaining generalizing i with
  | zero =>
    have hi : i.val = d := by omega
    have he : partialTape cmd t i.val = cmd.apply t := by
      funext j; simp [partialTape, hi, j.isLt]
    rw [he]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin d := ⟨i, by omega⟩
    have he : i = j.castSucc := Fin.ext rfl
    have run := (sweep_lane P cmd (partialTape cmd t i.val) j).trans
      (show StackRuns (code P) (2*n+1)
        (.sweep cmd j.succ (heads (updateLane cmd (partialTape cmd t i.val) j)))
        (bank (updateLane cmd (partialTape cmd t i.val) j))
        (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) by
          rw [← partial_succ cmd t j]
          exact ih j.succ (by dsimp [j]; omega))
    rw [show 2 * (n+1) + 1 = 2 + (2*n+1) by omega, he]
    exact run

/-- The entire deterministic sweep between native steps. It includes a final jump to
the ready state and has an exact linear-in-tracks cost. -/
theorem sweep_run (P : Table Q d) (cmd : Command Q d) (t : Fin d → Track) :
    StackRuns (code P) (2 * d + 1) (.sweep cmd 0 (heads t)) (bank t)
      (.ready cmd.next (heads (cmd.apply t))) (bank (cmd.apply t)) := by
  have hz : partialTape cmd t 0 = t := by funext j; simp [partialTape]
  simpa only [Fin.val_zero, hz] using sweep_suffix P cmd t d 0 (by simp)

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

/-- The decoded head of an encoded tape has exactly the original symbol. -/
theorem Alphabet.read_bits (a : Alphabet Γ g) (x : Γ) : a.read (a.bits x) = x := by
  unfold Alphabet.read
  split
  · rename_i h; exact a.bits.injective h.choose_spec
  · rename_i h; exact (h ⟨x, rfl⟩).elim

/-- Each synchronized bit-track move implements the exact symbol-tape move, including
when the first step enters previously unvisited blank cells. -/
theorem SymbolTape.track_move (t : SymbolTape Γ) (a : Alphabet Γ g) (j : Fin g)
    (write : Γ) (dir : Option Bool) :
    (t.move a.blank write dir).track a j = (t.track a j).move (a.bits write j) dir := by
  rcases t with ⟨l, x, r⟩
  cases dir with
  | none => rfl
  | some dir =>
    cases dir <;> cases l <;> cases r <;> simp [SymbolTape.move, SymbolTape.track, Track.move, a.blank_bits]

/-- Applying the compiled parallel movement commutes with encoding. -/
theorem tracks_apply (a : Alphabet Γ g) (c : TapeCommand Q Γ m) (ts : Fin m → SymbolTape Γ) :
    (c.tracks a).apply (tracks a ts) = tracks a (c.apply a.blank ts) := by
  funext j
  exact (SymbolTape.track_move ..).symm

/-- The bit-track simulation preserves every signed accepting multiplicity and its clock. -/
theorem track_paths (a : Alphabet Γ g) (P : TapeTable Q Γ m) (fuel : ℕ)
    (q : Q) (ts : Fin m → SymbolTape Γ) :
    paths (trackTable a P) fuel q (tracks a ts) = tapePaths P a.blank fuel q ts := by
  induction fuel generalizing q ts with
  | zero => rfl
  | succ n ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [paths, tapePaths]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change paths (trackTable a P) n c.next ((c.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, ih]
    | two l r =>
      change paths (trackTable a P) n l.next ((l.tracks a).apply (tracks a ts)) +
        paths (trackTable a P) n r.next ((r.tracks a).apply (tracks a ts)) = _
      rw [tracks_apply, tracks_apply, ih, ih]

end TeamPrivateTape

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

/-- Input preparation uses exactly the advertised word width per probe. -/
theorem inputBits_length (vs : List (Word w)) : (inputBits vs).length = vs.length * w := by
  induction vs with
  | nil => simp [inputBits]
  | cons v vs ih =>
    change (List.ofFn (fun i : Fin w => v.val.testBit i.val) ++ inputBits vs).length = (vs.length+1)*w
    rw [List.length_append, List.length_ofFn, ih, Nat.succ_mul, Nat.add_comm]

end TeamPrivateCall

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

theorem prefix_disjoint (s t : Finset (List Bool × TeamRAM.Sign)) :
    Disjoint (s.map (prepend false)) (t.map (prepend true)) := by
  apply Finset.disjoint_left.mpr
  rintro _ hs ht
  obtain ⟨⟨xs, a⟩, _, rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨⟨ys, b⟩, _, he⟩ := Finset.mem_map.mp ht
  change (true :: ys, b) = (false :: xs, a) at he
  simp at he

theorem mem_prefix (b c : Bool) (xs : List Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) :
    (c :: xs, v) ∈ s.map (prepend b) ↔ b = c ∧ (xs, v) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨ys, u⟩, hm, he⟩ := Finset.mem_map.mp h
    change (b :: ys, u) = (c :: xs, v) at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (b = c ∧ ys = xs) ∧ u = v := by simpa using he
    exact ⟨rfl, hm⟩
  · rintro ⟨rfl, hm⟩
    exact Finset.mem_map.mpr ⟨(xs, v), hm, rfl⟩

theorem nil_not_mem_prefix (b : Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) : ([], v) ∉ s.map (prepend b) := by
  intro h
  obtain ⟨⟨xs, u⟩, _, he⟩ := Finset.mem_map.mp h
  change (b :: xs, u) = ([], v) at he
  simp at he

/-- A choice string and sign occur precisely when replay consumes that string and
returns the indicated sign. -/
theorem mem_outcomes_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (bits : List Bool) (v : TeamRAM.Sign) :
    (bits, v) ∈ outcomes P fuel q t ↔
      (evaluate P fuel q t bits).map (fun x => sign x.1) = some v := by
  induction fuel generalizing q t bits with
  | zero => simp [outcomes, evaluate]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s => cases bits <;> simp [outcomes, evaluate, op, eq_comm]
    | one c => simpa [outcomes, evaluate, op] using ih c.next (c.apply t) bits
    | two l r =>
      cases bits with
      | nil =>
        simp only [outcomes, evaluate, op, Finset.mem_union, nil_not_mem_prefix]
        simp
      | cons b bits =>
        simp only [outcomes, evaluate, op, Finset.mem_union, mem_prefix]
        cases b <;> simp [ih]

/-- The finite sum of the signed terminal weights is the native tape's path sum. -/
theorem sum_outcomes (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track) :
    ∑ x ∈ outcomes P fuel q t, x.2.value = TeamPrivateTape.paths P fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [outcomes, TeamPrivateTape.paths]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s =>
      cases a <;> cases s <;>
        simp [outcomes, TeamPrivateTape.paths, op, sign, TeamRAM.Sign.value, TeamTape.haltWeight]
    | one c => simpa [outcomes, TeamPrivateTape.paths, op] using ih c.next (c.apply t)
    | two l r =>
      simp only [outcomes, TeamPrivateTape.paths, op]
      rw [Finset.sum_union (prefix_disjoint _ _), Finset.sum_map, Finset.sum_map]
      exact congrArg₂ Int.add (ih _ _) (ih _ _)

end TeamPrivateCall

end BorderVNP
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

theorem value_flip (ops : List Op) (f : Flags) (b : Bool) (v : List Bool) :
    value (.read 0 :: .nand :: ops) f (b :: v) = value ops f ((!b) :: v) := by
  cases b <;> rfl

theorem drop_prefix (tmp v : List Bool) (i : ℕ) :
    (tmp ++ v).drop (tmp.length + i) = v.drop i := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp

/-- The emitted instructions produce exactly one result and restore every earlier
stack bit. The continuation can be arbitrary, including further private choices. -/
theorem Term.value_emit (a : Term) (env : List ℕ) (ops : List Op)
    (f : Flags) (tmp bank : List Bool) :
    value (((a.emit tmp.length).expand env) ++ ops) f (tmp ++ bank) =
      value ops f (a.eval env (lookup bank) :: (tmp ++ bank)) := by
  induction a generalizing tmp ops with
  | lit b => rfl
  | paramBit a i => rfl
  | wire a =>
    change value ops f (((tmp ++ bank).drop (tmp.length + a.eval env)).head?.getD false :: _) = _
    rw [drop_prefix]
    rfl
  | not a ih =>
    simp only [emit, Stmt.expand, List.append_assoc, flip, List.singleton_append, eval]
    rw [ih]
    apply value_flip
  | and a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha]
    have h := hb (.nand :: .read 0 :: .nand :: ops) (a.eval env (lookup bank) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl
  | or a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha, value_flip]
    have h := hb (.read 0 :: .nand :: .nand :: ops) ((!(a.eval env (lookup bank))) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h, value_flip]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl

/-- Failed guards propagate to the signed halt, with all input bits restored. -/
theorem Term.value_guard (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.guard.expand env) ++ ops) f v =
      value ops ⟨f.ok && a.eval env (lookup v), f.minus⟩ v := by
  simpa [guard, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.guard :: ops) f [] v

/-- A sign instruction toggles parity without consuming a wire assignment. -/
theorem Term.value_sign (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.sign.expand env) ++ ops) f v =
      value ops ⟨f.ok, f.minus ^^ a.eval env (lookup v)⟩ v := by
  simpa [sign, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.sign :: ops) f [] v

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellAuxSlabs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.AuxSlabs

variable {n : ℕ}

end CellSparse.AuxSlabs

namespace CellMacro

open scoped Classical

/-- Execute the actual guesses, checker, and deterministic flag disposal before
an arbitrary signed continuation. A forced vector contributes exactly once. -/
theorem value_uniqueBlock (n : ℕ) (canonical : Fin n → Bool) (test : Prop) (check : List Op)
    (ops : List Op) (f : Flags) (bank : List Bool)
    (hcheck : ∀ (x : Fin n → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ bank) =
        value tail ⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ (List.ofFn x ++ bank)) :
    value (List.replicate n .guess ++ check ++ discardBlock n ++ ops) f bank =
      if test then value ops f bank else 0 := by
  classical
  simp only [List.append_assoc]
  rw [value_guessBlock]
  have step (x : Fin n → Bool) :
      value (check ++ (discardBlock n ++ ops)) f (List.ofFn x ++ bank) =
        if test ∧ x = canonical then value ops f bank else 0 := by
    rw [hcheck]
    have hd := value_discardBlock (List.ofFn x) bank ops
      (⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ : Flags)
    rw [List.length_ofFn] at hd
    rw [hd]
    by_cases h : test ∧ x = canonical
    · cases f
      simp [h]
    · simp [h, value_failed]
  simp_rw [step]
  by_cases h : test <;> simp [h]

end CellMacro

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

/-- The local word agrees position by position with the globally wired query. -/
theorem Wiring.read_eq (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Fin (R+1) → Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    (fun i => (G.slot (u,j) i).read pin (assignments ext int)) = G.word pin ext (int u) u j := by
  apply List.ofFn_injective
  exact (G.read_bits pin ext int u j).trans (G.read_bits pin ext (fun _ => int u) u j).symm

variable [Fintype Edge]

end TeamContraction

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

def demandInput (x : Ports (fun _ : Ends n => h*b)) (v : Vertex (n+1)) :
    DemandBasis n b h v :=
  ⟨fun e _ => (wordBits _).symm (x (e,false)), fun e _ => (wordBits _).symm (x (e,true))⟩

variable {E : Type*} [CommRing E]

/-- The tensor contraction for a selected term is exactly the indicated
local linear map on the supply tensor. This reindexes the actual bit-word
assignments using the integer basis `Fin (2^width)`. -/
theorem packet_value (table : TableEntry n b h K s → E) (D : ℕ) (u : Selector n K h)
    (x : Ports (fun _ : Ends n => h*b)) :
    (packetNetwork D b s u).value (packetTables table D u) x =
      ∑ z : (e : Edge (n+1)) → Fin (2 ^ payload (onEdge s) u.2 e),
        ∏ v, table ⟨u,v,demandInput x v,edgeAssignment Prod.fst head z v⟩ := by
  let code : (packetNetwork D b s u).Assignment ≃
      (∀ e, Fin (2 ^ payload (onEdge s) u.2 e)) :=
    Equiv.piCongrRight fun _ => (wordBits _).symm
  exact Fintype.sum_equiv code _ _ fun _ => rfl

/-- A single packet, after ordinary summation over its selectors, realizes
exactly its antipodal equality checks. -/
theorem packet_sum (table : TableEntry n b h K s → E) (ht : ValidTables table) (D : ℕ)
    (x : Ports (fun _ : Ends n => h*b)) :
    (∑ u, (packetNetwork D b s u).value (packetTables table D u) x) =
      ∏ e : Vertex n, if x (e,false) = x (e,true) then 1 else 0 := by
  simp_rw [packet_value]
  refine (ht.read (demandInput x)).trans ?_
  simp only [demandInput, Equiv.apply_eq_iff_eq]

/-- Label every selected position with one gadget-count event. Interpreting
the tagged contraction yields the cube identity over the formal parameter
ring, without evaluating the parameter variables. -/
theorem packet_sum_tagged {Param Gadget : Type*} (pos : TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ValidTables (values ∘ pos)) (D : ℕ)
    (x : Ports (fun _ : Ends n => h*b)) :
    (∑ u : Selector n K h, ∑ z : (packetNetwork D b s u).Assignment,
      interpret values (assignmentEntry (packetNetwork D b s u)
        (packetTables (fun i => gadget (Param := Param) (pos i)) D u) z x)) =
      ∏ e : Vertex n, if x (e,false) = x (e,true) then 1 else 0 := by
  have h := congrArg (C : E →+* MvPolynomial Param E) (packet_sum (values ∘ pos) ht D x)
  simpa only [Network.value, Network.read, assignmentEntry, packetTables, map_sum, map_prod,
    interpret_gadget, apply_ite C, map_one, map_zero, Function.comp_apply] using h

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLink
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A normal return from an installed finite routine enters the caller's continuation at
the same clock tick. Ports outside the embedding retain their contents. -/
theorem routine {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (label : rt.State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename ports (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) (installStacks ports base s) resume (installStacks ports base out) := by
  have h := run.lift ports hp (fun q => q.elim resume label) base (by
    rintro (_ | q) hc
    · contradiction
    · exact rows q)
  exact h

/-- Link a same-port routine without changing its stack representation. -/
theorem routine_id {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode K R) (label : rt.State → R) (resume : R)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename id (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) s resume out := by
  have e (z : Stacks K) : installStacks id s z = z := funext fun i => installStacks_at Function.injective_id s z i
  simpa only [e] using routine run target id Function.injective_id label resume s rows

end TeamLink

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Congruence reduction gives enough distinct initial tiles for every
intermediate stage, uniformly in the varying cover level. -/
theorem tiles_mono (I : Type*) [Fintype I] {l z : ℕ} (h : l ≤ z) :
    Fintype.card (I → Deck l) ≤ Fintype.card (I → Deck z) :=
  Fintype.card_le_of_surjective (fun x i => deckReduction h (x i))
    (Function.Surjective.piMap fun _ : I => deckReduction_surjective h)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPowerCopies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing Shortening MvPolynomial
open scoped Classical BigOperators

variable {D b c : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]

omit [Fintype Param] in
/-- The interpreted grouped box contracts exactly as the product of all the
conditioned copies on independent external words. -/
theorem value_repeatedTags {N : Network D P bits} {E : Type*} [CommSemiring E]
    (tags : Fin c → N.Tables (Entry Param Gadget)) (values : Gadget → E)
    (x : Ports (fun p : Fin c × P => bits p.2)) :
    (N.repeatGrid c).value (fun v z y => interpret values (repeatedTags tags v z y)) x =
      ∏ i, N.value (fun v z y => interpret values (tags i v z y)) (fun p => x (i,p)) := by
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (N.repeatWords c)
  intro a
  simp only [Network.read, repeatedTags, map_prod, gridSlice, Network.repeatWords]
  exact Finset.prod_comm

namespace PowerWords

theorem child_sum (i : I) (sel : PowerSlot Team Param b → Bool) :
    (∑ w, slotPower w (sel w)) =
      ∑ w : PowerSlot (I × Team) Param b, slotPower w
        (if w.1.1 = i then sel (w.1.2,w.2) else false) := by
  simp only [PowerSlot, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rfl
  · intro j _ hji
    simp [hji]
  · simp

/-- Parallel packs use the pair of the child index and its batch as their
new batch label. All seed and initial sites retain their own local tables. -/
noncomputable def parallel {N : I → Network D P bits}
    (tags : ∀ i, (N i).Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b (N i) (tags i)) :
    PowerWords (I × Team) Param Gadget b (Network.parallel N) (Network.parallelTables N tags) where
  site w := ⟨w.1.1, (words w.1.1).site (w.1.2, w.2)⟩
  selected v z x w := if w.1.1 = v.1 then
    Network.parallelTables N (fun i => (words i).selected) v z x (w.1.2, w.2) else false
  located v z x w hb := by
    rcases v with ⟨i,v⟩
    rcases w with ⟨⟨j,t⟩,p,k⟩
    split at hb
    · rename_i hj
      change j = i at hj
      subst j
      exact congrArg (Sigma.mk i) ((words i).located v _ _ (t,p,k) hb)
    · contradiction
  exact v z x := by
    rcases v with ⟨i,v⟩
    change (counters (tags i v _ _)).1 = _
    refine ((words i).exact v _ _).trans ?_
    exact child_sum i (Network.parallelTables N (fun i => (words i).selected) ⟨i,v⟩ z x)

end PowerWords
end Diagonal.CellEntries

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

/-- A block contributes exactly one occurrence per factor and copy. -/
theorem BoxBlock.length_visits (b : BoxBlock) : b.visits.length = b.copies * b.factors.length := by
  simp [visits, List.length_flatMap, List.map_const']

/-- The sparse directory visits exactly the local factors in the specified cell semantics. -/
theorem Directory.blocks_visits (D : Directory) : D.blocks.flatMap BoxBlock.visits = D.occurrences := by
  rcases D with ⟨boxes, rs, counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [blocks, occurrences, BoxBlock.visits] at ih ⊢ <;> exact ih

theorem flatActs {α : Type*} (xs : List α) (emit : α → List Op)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, ∀ ops f v, value (emit x ++ ops) f v = value ops (step (lookup v) f x) v)
    (ops : List Op) (f : Flags) (v : List Bool) :
    value (xs.flatMap emit ++ ops) f v = value ops (xs.foldl (step (lookup v)) f) v := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.foldl_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Folding a sequence of compact fragments composes their flag updates. -/
theorem sequence_acts {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, Acts (s x) e (fun bank f => step bank f x)) :
    Acts (sequence (xs.map s)) e (fun bank f => xs.foldl (step bank) f) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flatActs xs _ step h ops f v

/-- One loop body suffices for every copy in an interval. -/
theorem loop_acts (n : ℕ) (s : Stmt) (e : List ℕ) (step : (ℕ → Bool) → Flags → ℕ → Flags)
    (h : ∀ i < n, Acts s (i :: e) (fun bank f => step bank f i)) :
    Acts (.loop (.lit n) s) e (fun bank f => (List.range n).foldl (step bank) f) :=
  fun ops f v => flatActs _ _ _ (fun i hi => h i (List.mem_range.mp hi)) ops f v

theorem shift_zip {α : Type*} (xs : List α) (n k : ℕ) :
    xs.zipIdx (n+k) = (xs.zipIdx k).map (fun z => (z.1, n + z.2)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_assoc]
    exact congrArg _ (ih (k + 1))

theorem indexedVisits (base stride count start : ℕ) (fs : List Factor) :
    ((List.range count).flatMap (fun i => fs.map (fun f => (⟨f, base+i*stride, i⟩ : Occurrence)))).zipIdx start =
      (List.range count).flatMap (fun i => fs.zipIdx.map (fun fj =>
        ((⟨fj.1, base+i*stride, i⟩ : Occurrence), start+i*fs.length+fj.2))) := by
  induction count with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.zipIdx_append, ih]
    congr 1
    have hl := BoxBlock.length_visits (⟨base, n, stride, fs⟩ : BoxBlock)
    simp only [BoxBlock.visits] at hl
    rw [hl, List.zipIdx_map, ← Nat.add_zero (start + n * fs.length),
      shift_zip fs (start + n * fs.length) 0]
    simp [List.map_map, Function.comp_def]

theorem block_acts (b : BoxBlock) (start : ℕ) (body : FactorBody) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (b.fragment start body) e (fun bank st => (b.visits.zipIdx start).foldl (step bank) st) := by
  let g (i : ℕ) (z : Factor × ℕ) : Occurrence × ℕ :=
    (⟨z.1, b.base + i * b.stride, i⟩, start + i * b.factors.length + z.2)
  have hk := loop_acts b.copies _ e (fun bank st i =>
    b.factors.zipIdx.foldl (fun s z => step bank s (g i z)) st) (fun i _ => sequence_acts
      b.factors.zipIdx _ (i :: e) (fun bank st z => step bank st (g i z)) (fun z _ =>
        h z.1 (.add (.add (.lit start) (.mul (.index 0) (.lit b.factors.length))) (.lit z.2))
          (.add (.lit b.base) (.mul (.index 0) (.lit b.stride))) (.index 0) (i :: e)))
  intro ops st v
  unfold BoxBlock.fragment
  rw [hk ops st v]
  simp only [BoxBlock.visits, indexedVisits, List.foldl_flatMap, List.foldl_map, g]

/-- The unexpanded sparse scan produces the same signed guard-state update as
visiting the complete list of indexed factor occurrences. -/
theorem sweep_acts (body : FactorBody) (bs : List BoxBlock) (start : ℕ) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (sweep body bs start) e (fun bank st =>
      ((bs.flatMap BoxBlock.visits).zipIdx start).foldl (step bank) st) := by
  induction bs generalizing start with
  | nil => intro _ _ _; rfl
  | cons b bs ih =>
    intro ops f v
    simp only [sweep, Stmt.expand, List.append_assoc, List.flatMap_cons, List.zipIdx_append,
      List.foldl_append, BoxBlock.length_visits]
    rw [block_acts b start body e step h, ih]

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

/-- Prefix flags count exactly the strict predecessors used in the manuscript's route. -/
theorem count_matches (bank : ℕ → Bool) (s : Port) (w t i : ℕ) :
    count (selects bank s w t) i = earlier bank s w t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [count, ih]
    by_cases h : t = label bank s w i <;> simp [earlier, List.range_succ, selects, h, eq_comm]

/-- Every flag of a passing checker is the Boolean equality to the exact occurrence
rank. The remaining constraints are precisely the original sparse profile semantics. -/
theorem accept_iff (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (flags : Flags) :
    Accept bank copies s w hist routes flags ↔
      profileValid bank copies s w hist routes ∧
      ∀ t < hist.length, ∀ i ≤ copies, ∀ k ≤ copies,
        flags t i k = decide (earlier bank s w t i = k) := by
  constructor
  · rintro ⟨hr,hc,hl⟩
    have correct (t : ℕ) (ht : t < hist.length) (i : ℕ) (hi : i ≤ copies) (k : ℕ) (hk : k ≤ copies) :
        flags t i k = decide (earlier bank s w t i = k) := by
      simpa only [count_matches] using (valid_iff copies copies _ _).mp (hc ⟨t,ht⟩).1 i hi k hk
    refine ⟨⟨hr,?_,?_⟩,correct⟩
    · intro t
      have hh := (hc t).2.2
      rw [correct _ t.isLt _ le_rfl _ (hc t).2.1, decide_eq_true_eq] at hh
      exact hh
    · intro r hm
      have h := hl r hm
      refine ⟨h.1,?_⟩
      intro i hi hm lane hl
      have hk : earlier bank s w r.term i ≤ copies :=
        (count_matches bank s w r.term i) ▸ (count_le _ i).trans hi.le
      exact h.2 i hi _ hk lane hl hm (by rw [correct _ h.1 _ hi.le _ hk]; simp)
  · rintro ⟨⟨hr,hc,hl⟩,correct⟩
    refine ⟨hr,?_,?_⟩
    · intro t
      have hk : hist[t] ≤ copies := by
        rw [← hc t, ← count_matches]; exact count_le _ _
      refine ⟨(valid_iff ..).mpr ?_, hk, ?_⟩
      · intro i hi k hk
        rw [count_matches]; exact correct _ t.isLt _ hi _ hk
      · rw [correct _ t.isLt _ le_rfl _ hk, hc t]; simp
    · intro r hm
      have h := hl r hm
      refine ⟨h.1, ?_⟩
      intro i hi k hk lane hLane hs hflag
      rw [correct _ h.1 _ hi.le _ hk,decide_eq_true_eq] at hflag
      rw [← hflag]
      exact h.2 _ hi hs _ hLane

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalHost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

omit [Fintype Cell] in
/-- At common public end bits, each site reads precisely the corresponding
wire in the inverse of the public/private assignment bijection. -/
theorem siteWord_common (v : N.Site) (i : {e : N.Edge // N.src e = v ∨ N.dst e = v})
    (privateBits : ∀ c, N.InsideAssignment cell c) (common : LiveBit N cell → Bool) :
    siteWord N cell v i privateBits (fun _ => common) =
      (N.cellAssignmentEquiv cell).symm ((fun e j => common ⟨e,j⟩), privateBits) i.val := by
  funext j
  by_cases h : cell (N.src i.val) = cell (N.dst i.val)
  · simp [siteWord, Network.cellAssignmentEquiv, h]
  · simp [siteWord, Network.cellAssignmentEquiv, h]

variable {Param Gadget : Type*}

/-- The product of local tags becomes the unexpanded tagged path when
public wires have one common bit at their two ends. -/
theorem prod_cellTag_common (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) (common : LiveBit N cell → Bool) :
    (∏ c, cellTag N cell tags x privateBits (fun _ => common) c) =
      assignmentEntry N tags
        ((N.cellAssignmentEquiv cell).symm ((fun e j => common ⟨e,j⟩), privateBits)) x := by
  change (∏ c, ∏ v : {v : N.Site // cell v = c}, _) = _
  simp_rw [siteWord_common]
  exact Fintype.prod_fiberwise cell (N.read tags ((N.cellAssignmentEquiv cell).symm
    ((fun e j => common ⟨e,j⟩), privateBits)) x)

/-- Replacing separated cube ends by common words recovers the pinned
host value exactly, even when a selected scalar table entry evaluates to zero. -/
theorem host_common (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c)
    (single : SingleSlot n d blocks width → Bool) (pairs : Packet n d blocks → Vertex n → Fin width → Bool) :
    let a := (commonEquiv n d blocks width).symm (single, pairs)
    host N cell slot tags x privateBits single (fun p e => pairs p e.1) =
      if ∀ i ∉ Set.range slot, a i = false then
        assignmentEntry N tags
          ((N.cellAssignmentEquiv cell).symm ((fun e j => a (slot ⟨e,j⟩)), privateBits)) x
      else 0 := by
  dsimp only
  simp only [host, readEnd_common, and_self, prod_cellTag_common]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCommonAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial Branch VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

variable {a b h copies width : ℕ}

/-- The common finite chart field also realizes the fixed cube table identity,
at the exact same scalar addresses used in the diagonal tally. -/
theorem AdvisedBranch.cube_tables {G : PaidIdentity K D m}
    {x : Cube.TableEntry a b h copies width → K} (hx : Cube.ValidTables x)
    {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G x q k s ord}
    (chart : AdvisedBranch R) :
    Cube.ValidTables (fun j => algebraMap R.E₀ chart.E (R.entry (Sum.inr j))) :=
  hx.specializeWith G (algebraMap R.E₀ chart.E ∘ R.entry) chart.preserves_tables

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetAux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Gadget

/-- A prefix of the tally is exactly the number of selected occurrences in the list prefix. -/
theorem count_prefix (D : Directory) (id : ℕ) (bank : ℕ → Bool) {n : ℕ} (hn : n ≤ D.occurrences.length) :
    Prefix.count (matchAt D id bank) n =
      ((D.occurrences.take n).map (selected id bank)).count true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < D.occurrences.length := hn
    rw [Prefix.count, ih hn'.le, ← List.take_concat_get' D.occurrences n hn']
    simp only [List.map_append, List.map_singleton, List.count_append, matchAt, List.getElem?_eq_getElem hn',
      Option.any_some]
    cases selected id bank D.occurrences[n] <;> simp

/-- The final counter is the count in the original ordered occurrence scan. -/
theorem count_matches (D : Directory) (id : ℕ) (bank : ℕ → Bool) :
    Prefix.count (matchAt D id bank) D.occurrences.length =
      (D.occurrences.map (selected id bank)).count true := by
  simpa using count_prefix D id bank le_rfl

/-- The tally checker fixes every flag and compares the supplied count to its true value. -/
theorem accept_iff (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) :
    Accept cap off bits id D b ↔
      word (Profile.data off b) bits = Prefix.count (matchAt D id (Profile.data off b)) cap ∧
      ∀ i ≤ cap, ∀ k ≤ cap, b (Prefix.address 0 cap i k) =
        decide (Prefix.count (matchAt D id (Profile.data off b)) i = k) := by
  let m := matchAt D id (Profile.data off b)
  rw [Accept, Prefix.valid_iff]
  constructor
  · rintro ⟨h, final⟩
    have hc := Prefix.count_le m cap
    exact ⟨final (Prefix.count m cap) hc (by rw [h cap le_rfl _ hc]; simp [m]), h⟩
  · rintro ⟨h, flags⟩
    refine ⟨flags, fun k hk hf => ?_⟩
    rw [flags cap le_rfl k hk, decide_eq_true_eq] at hf
    exact h.trans hf

/-- Physical row-major index of each flag in the square. -/
theorem flagAddress (cap : ℕ) (i k : Fin (cap+1)) :
    Prefix.address 0 cap i k = (finProdFinEquiv (i,k)).val := by
  change 0 + i.val * (cap+1) + k.val = k.val + (cap+1) * i.val
  ring

theorem canonicalAux_at (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (i k : Fin (D.occurrences.length + 1)) :
    canonicalAux D id bank (finProdFinEquiv (i,k)) = decide (Prefix.count (matchAt D id bank) i = k) := by
  exact congrArg (fun z : Fin (D.occurrences.length+1) × Fin (D.occurrences.length+1) =>
    decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)) (finProdFinEquiv.symm_apply_apply (i,k))

/-- Reading the prepended square agrees with the original wire assignment after it.
The report passes precisely when it is the selected count, with exactly one full
auxiliary vector. -/
theorem accept_stack_iff (D : Directory) (id : ℕ) (bits : List ℕ) (v : List Bool)
    (x : Fin ((D.occurrences.length+1)*(D.occurrences.length+1)) → Bool) :
    let cap := D.occurrences.length
    Accept cap ((cap+1)*(cap+1)) bits id D (lookup (List.ofFn x ++ v)) ↔
      word (lookup v) bits = (D.occurrences.map (selected id (lookup v))).count true ∧
        x = canonicalAux D id (lookup v) := by
  let cap := D.occurrences.length
  let b := lookup (List.ofFn x ++ v)
  have hd : Profile.data ((cap+1)*(cap+1)) b = lookup v := funext (lookup_after_prefix x v)
  have hg (i k : Fin (cap+1)) : b (Prefix.address 0 cap i k) = x (finProdFinEquiv (i,k)) := by
    rw [flagAddress]
    exact lookup_prefix x v _
  change Accept cap ((cap+1)*(cap+1)) bits id D b ↔ _
  rw [accept_iff, hd, count_matches]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨i,k⟩, rfl⟩ := (finProdFinEquiv (m := cap+1) (n := cap+1)).surjective q
    rw [canonicalAux_at, ← hg]
    exact h i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl i hi k hk
    let i' : Fin (cap+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (cap+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg i' k').trans (canonicalAux_at ..)

end CellSparse.Gadget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalTally
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
variable (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- Independent original host-site cable words read on the path. -/
noncomputable def pathEdges (a : Path N cell n d blocks b h K s) : PowerSites.LocalEdges N :=
  fun v i => siteWord N cell v i a.1 (fun dir bit => readEnd a.2.1 a.2.2.1 dir (slot bit))

/-- The chosen scalar event at one packet and one cube vertex. -/
noncomputable def pathExtra (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : Entry Param Gadget :=
  (packetNetwork D b s (a.2.2.2.1 pv.1)).read
    (packetTables (fun g => gadget (Param := Param) (pos pv.1 g)) D (a.2.2.2.1 pv.1))
    (a.2.2.2.2 pv.1) (a.2.2.1 pv.1) pv.2

omit [Fintype Cell] [DecidableEq Cell] [Fintype Param] [Fintype Gadget] in
theorem pathExtra_scalar (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : (counters (pathExtra (Param := Param) pos a pv)).1 = 0 := rfl

omit [Fintype Param] [Fintype Gadget] in
/-- A passing path has exactly the product of its original cell factors
and the individual selected cube-position tags. -/
theorem pathTag_eq_product (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    pathTag N cell slot tags x pos a =
      (∏ v, tags v (pathEdges slot a v) (fun p => x p.val)) * ∏ pv, pathExtra pos a pv := by
  have eq : ∏ pv, pathExtra (Param := Param) pos a pv =
      ∏ i, assignmentEntry (packetNetwork D b s (a.2.2.2.1 i))
        (packetTables (fun g => gadget (Param := Param) (pos i g)) D (a.2.2.2.1 i))
        (a.2.2.2.2 i) (a.2.2.1 i) := Fintype.prod_prod_type _
  rw [eq]
  unfold pathTag globalEntry host at hpass ⊢
  split_ifs at hpass ⊢
  · exact congrArg (· * _) (Fintype.prod_fiberwise cell (fun v => tags v (pathEdges slot a v) (fun p => x p.val)))
  · simp at hpass

/-- Ownership of the actual physical factors for the chosen minimizing
coordinate. Both an original cell site and a cube vertex route by their
symbol in that coordinate. -/
def pathOwner (label : Cell → Label (n+1) d) (team : Fin d → Team)
    (a : Path N cell n d blocks b h K s) : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) → Team :=
  let i := chosen b s a.2.2.2.1
  Sum.elim (fun v => team (label (cell v) i)) (fun pv => team (vertexLabel pv.1 pv.2 i))

variable (words : PowerWords Team Param Gadget B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Team)

/-- Distributed tallies, using precisely one slot for each original weighted
occurrence, even when several occur in the same packed host box. -/
noncomputable def pathTally (a : Path N cell n d blocks b h K s) : Tally Team Param Gadget B :=
  words.localTally (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a) (pathOwner label team a)

/-- Each passing path's polynomial is the monomial reconstructed from its
team-owned multiplicities and original binary power choices. -/
theorem interpret_path_tally (values : Gadget → E) (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    interpret values (pathTag N cell slot tags x pos a) =
      monomial (pathTally slot tags x pos words label team a).exponents
        ((pathTally slot tags x pos words label team a).coefficient values) := by
  have eq := pathTag_eq_product slot tags x pos a hpass
  rw [eq]
  exact words.interpret_local_product (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a)
    (pathOwner label team a) values (pathExtra_scalar pos a) (eq ▸ hpass)

end Cube.Physical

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

/-- The register invariant at row boundaries. -/
def Frame.Ready {w : ℕ} (f : Frame) (i : ℕ) (s : Bank w) : Prop :=
  (s 0).val = 0 ∧ (s 1).val = 1 ∧ (s 2).val = 3 ∧ (s 3).val = f.team ∧
    (s 4).val = f.base ∧ (s 5).val = f.count ∧ (s 6).val = i

/-- The fixed sixteen-instruction setup visits the three frame words in order. -/
def setupTrace {w : ℕ} (pub : Arg → Word w) (m : Memory w) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, tick w, tick w, tick w, loadEvent m (pub 0).val,
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 14),
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 15), tick w]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallInversion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A successful structured sequence has a split into its exact component histories. -/
theorem seq_split {a b : Code} {s m es t mt}
    (h : Runs pub macros (.seq a b) s m es t mt) :
    ∃ gs u mu hs, es = gs ++ hs ∧ Runs pub macros a s m gs u mu ∧ Runs pub macros b u mu hs t mt := by
  cases h with
  | atom ha _ _ => cases ha
  | seq first second => exact ⟨_,_,_,_,rfl,first,second⟩

/-- Running the private-call opcode neither writes memory nor alters its bank.
It records exactly one accepting path of the addressed private computation. -/
theorem private_iff {j : Macro} {a l : Reg} {s m es t mt} :
    Runs pub macros (.call j a l) s m es t mt ↔
      let act : TeamTranscript.Action (Word w) := .burst (s a).val (s l).val
      (s a).val + (s l).val ≤ 2^w ∧ t = s ∧ mt = m ∧ ∃ o : Outcome,
        macros j (TeamRAM.previous m act) o.1 = some o.2 ∧
        es = [⟨act, TeamRAM.previous m act, o.1, o.2⟩] := by
  dsimp only
  constructor
  · intro run
    cases run with
    | @atom _ _ _ act t sign bits _ ha hs =>
      simp only [Code.atom, TeamRAM.Instr.action] at ha
      split at ha
      next fits =>
        cases Option.some.inj ha
        simp only [TeamRAM.Instr.advance, Code.atom, TeamRAM.previous, List.length_ofFn,
          ite_true, Option.map_eq_some_iff] at hs
        obtain ⟨o,ho,h⟩ := hs
        cases h
        exact ⟨fits,rfl,rfl,⟨bits,_⟩,ho,rfl⟩
      next => contradiction
  · rintro ⟨fits,rfl,rfl,⟨bits,sign⟩,ho,rfl⟩
    apply Runs.atom rfl
    · simp [Code.atom, TeamRAM.Instr.action, fits]
    · simp [Code.atom, TeamRAM.Instr.advance, TeamRAM.previous] at ho ⊢
      exact ho

/-- For a true guard a returned loop trace splits into one body and its tail. -/
theorem while_next {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : s x < s y) :
    ∃ gs u mu hs, es = tick w :: (gs ++ hs) ∧ Runs pub macros body s m gs u mu ∧
      Runs pub macros (.whileLt x y body) u mu hs t mt := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => contradiction
  | whileStep _ first tail => exact ⟨_,_,_,_,rfl,first,tail⟩

/-- A false guard ends the loop immediately with a single unsigned tick. -/
theorem while_last {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : ¬ s x < s y) :
    es = [tick w] ∧ t = s ∧ mt = m := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => exact ⟨rfl,rfl,rfl⟩
  | whileStep => contradiction

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISANativeTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Syntactic test for a program containing only native tags, allowing both alternatives of
a binary guess and excluding the separate sign and private-call tags. -/
def Code.nativeOnly : Code → Bool
  | .call .. | .sign .. => false
  | .seq a b | .choose a b | .ifLt _ _ a b | .ifEq _ _ a b => a.nativeOnly && b.nativeOnly
  | .whileLt _ _ a => a.nativeOnly
  | _ => true

/-- Every unsigned choice-free program consists of native tags. -/
theorem Code.nativeOnly_of_unsigned (c : Code) (h : c.unsigned = true) : c.nativeOnly = true := by
  induction c <;> simp_all [Code.unsigned,Code.nativeOnly,Bool.and_eq_true]

theorem emit_tag (c : Code) (ok : c.nativeOnly = true) {p : ℕ} (lab : ℕ → Fin p) (pc a b : ℕ) :
    (c.emit lab pc a b).2 = .native := by
  induction c generalizing a b with
  | seq l r ih ih' | ifEq _ _ l r ih ih' | ifLt _ _ l r ih ih' | choose l r ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Code.emit]
    repeat' split
    all_goals first | rfl | exact ih hl .. | exact ih' hr ..
  | whileLt _ _ body ih =>
    simp only [Code.emit]
    split
    · rfl
    · exact ih ok ..
  | _ => first | rfl | contradiction

/-- Every emitted PC, including the fall-through halt, has the ordinary native tag. -/
theorem Code.program_tag_native (c : Code) (ok : c.nativeOnly = true) (pc : Fin (c.slots+1)) :
    c.program.tag pc = .native := by
  change (c.row pc).2 = _
  rw [Code.row]
  split
  · exact emit_tag c ok ..
  · rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Native layout branches give a fully native dispatch table, even when the number of
selectors and coordinates is a symbolic parameter. -/
theorem dispatch_nativeOnly {count a : ℕ} (branch : Fin count → Fin a → Bool → Code)
    (native : ∀ k i owner, (branch k i owner).nativeOnly = true) : (dispatch branch).nativeOnly = true := by
  have scanNative (key : Reg) (step : Code) (hs : step.nativeOnly = true) (l : ℕ) (f : Fin l → Code)
      (hf : ∀ i, (f i).nativeOnly = true) : (scan key step f).nativeOnly = true := by
    induction l with
    | zero => rfl
    | succ l ih =>
      simp only [scan,Code.nativeOnly,hf,hs,Bool.true_and]
      exact ih _ (fun j => hf j.succ)
  have lookup (idx : Indexing) {l : ℕ} (f : Fin l → Code) (hf : ∀ i, (f i).nativeOnly = true) :
      (idx.lookup f).nativeOnly = true := by
    simp only [Indexing.lookup,Code.nativeOnly,Bool.true_and]
    exact scanNative _ _ (by cases idx <;> rfl) _ f hf
  apply lookup
  intro k
  apply lookup
  intro i
  simp [ownerCode,Code.nativeOnly,native]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsPositive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

theorem positive_atom {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {c : Code} {sgn : TeamRAM.Sign} {bs : List Bool} {old : List (Word w)}
    (hn : c.positive = true) (hc : c.isAtom = true)
    (ha : (c.atom pub macros s).advance bs old = some (t,sgn)) : sgn = .plus := by
  cases c <;> simp only [Code.positive, Code.isAtom, Bool.false_eq_true] at hc hn <;> try contradiction
  all_goals simp only [Code.atom] at ha
  case' binary => split at ha
  case' sign b => cases b <;> simp only [Code.positive, Bool.false_eq_true] at hn
  all_goals
    cases bs <;> cases old with
    | nil => simp_all [TeamRAM.Instr.advance]
    | cons a «as» => cases «as» <;> simp_all [TeamRAM.Instr.advance]

/-- Every recorded event of positive assembly contributes the multiplicative unit to its path weight. -/
theorem Runs.positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt c} (r : Runs pub macros c s m es t mt) (hn : c.positive = true) :
    ∀ e ∈ es, e.sign = .plus := by
  induction r with
  | atom hc _ ha => simpa using positive_atom hn hc ha
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    exact fun e he => (List.mem_append.mp he).elim (a ha e) (b hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    have h := ih (by split <;> assumption)
    simp_all [tick, choiceTick]
  | whileDone => simp [tick]
  | whileStep _ _ _ a b =>
    have h := a hn
    have j := b hn
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact (List.mem_append.mp he).elim (h e) (j e)

namespace Pins

/-- All chronological events in the preparation branch have positive sign. The fresh
guess for each index bit contributes unit weight. -/
theorem preparePins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros preparePins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

end Pins

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeCallState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Erase the external event of a private call for the purpose of comparing post-states. -/
def Code.eraseCalls : Code → Code
  | .call .. => .nop
  | .seq a b => .seq a.eraseCalls b.eraseCalls
  | .ifEq x y a b => .ifEq x y a.eraseCalls b.eraseCalls
  | .ifLt x y a b => .ifLt x y a.eraseCalls b.eraseCalls
  | .choose a b => .choose a.eraseCalls b.eraseCalls
  | .whileLt x y a => .whileLt x y a.eraseCalls
  | c => c

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Erasing successful calls preserves the exact final registers and external words.
The erased program is only used to compare states of already returning native paths. -/
theorem Runs.eraseCalls {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt) :
    ∃ fs, Runs pub mac c.eraseCalls s m fs t mt := by
  induction r with
  | @atom c s m a t z bits hc ha hs =>
    have original := Runs.atom hc ha hs
    cases c <;> try exact ⟨_,original⟩
    case call =>
      obtain ⟨_,rfl,hm,_⟩ := CellDispatch.private_iff.mp original
      rw [hm]
      exact ⟨_,Runs.localStep m rfl rfl⟩
    all_goals simp [Code.isAtom] at hc
  | seq _ _ ih ih' =>
    obtain ⟨fs,a⟩ := ih
    obtain ⟨gs,b⟩ := ih'
    exact ⟨_,a.seq b⟩
  | ifEq _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.ifEq (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | ifLt _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.ifLt (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | choose bit _ ih =>
    obtain ⟨fs,h⟩ := ih
    exact ⟨_,.choose bit (by simpa only [apply_ite Code.eraseCalls] using h)⟩
  | whileDone h => exact ⟨_,.whileDone h⟩
  | whileStep g _ _ ih ih' =>
    obtain ⟨fs,a⟩ := ih
    obtain ⟨gs,b⟩ := ih'
    exact ⟨_,.whileStep g a b⟩

/-- All private directory outcomes on fixed input yield the same complete continuation
state, even when they have different tapes, runtimes and signs. -/
theorem CellDispatch.same_post {s m es t mt fs z mz} (r : Runs pub mac callOwnedCells s m es t mt)
    (r' : Runs pub mac callOwnedCells s m fs z mz) : t = z ∧ mt = mz := by
  obtain ⟨_,a⟩ := r.eraseCalls
  obtain ⟨_,b⟩ := r'.eraseCalls
  exact (a.unique_of_deterministic (by decide) b).2

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingWireChecks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The successive native snapshots, each preserving its own processor input and
scheduling table. Every used leg may be read at a different instant. -/
structure WireSnapshots (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (w : ℕ) where
  /-- Input to the header check at each team. -/
  header : ∀ u, TransferBank G pin ext L.width w L.header u
  /-- Memory from which the source bit is read. -/
  source : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header u
  /-- Memory used in each comparison of two routed positions. -/
  relay : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header v
  /-- Memory at the beginning of a complete suffix scan. -/
  padding : ∀ u, TransferBank G pin ext L.width w L.header u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewPorts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction

variable {R r w link : ℕ}

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Read the literal or the live (possibly clamped) pin input before exterior sewing. -/
def freeBits (pin : Fin d → Bool) : FreePort R r (G.program.length+t) → Bool
  | (u,j,.inl a) => (G.program ++ List.ofFn (G.literal u j))[a.val]'(by simp)
  | (u,j,.inr a) => liveBit u pin (finProdFinEquiv (j,a)).val

/-- At every named end the prewired physical table reads the original
literal, pin or common exterior bit specified by the partition. -/
theorem publicBits_at (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (x : FreePort R r (G.program.length+t) ⊕ (Bool × Exterior R r link)) :
    let p := publicPortEquiv R r (G.program.length+t) link x
    ParseBatch.Prewire.publicBits G p.1 pin ext p.2 =
      Sum.elim (freeBits G pin) (fun e => ext e.2) x := by
  rcases x with ⟨u,j,a | a⟩ | ⟨s,b,j,z⟩
  · dsimp only
    rw [publicPortEquiv_literal]
    exact publicBits_literal G u pin ext j a
  · dsimp only
    rw [publicPortEquiv_pin]
    exact publicBits_pin G u pin ext j a
  · dsimp only
    rw [publicPortEquiv_exterior]
    calc
      _ = ext (Layout.blockOf (fieldTeam b s) ((fieldTeam b s).succAbove (fieldRank b s))
        ((fieldTeam b s).ne_succAbove (fieldRank b s)),j,z) :=
        publicBits_exterior G (fieldTeam b s) pin ext j (fieldRank b s) z
      _ = ext (b,j,z) := by simp only [succAbove_fieldRank, blockOf_fieldTeam]

end Diagonal.ExternalSew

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

theorem packetPrefix_length (p : ReferencePacket w d) :
    ((p.entry ++ List.ofFn p.extension).flatMap wordBits).length = p.offset := by
  rw [OAI.Computability.BorderVNP.TeamTapeHandoff.wordData_length, List.length_append, List.length_ofFn, ReferencePacket.offset, Nat.mul_comm]

/-- The reference field occupies exactly the last `d` bits. -/
theorem ReferencePacket.bits_length (p : ReferencePacket w d) : p.bits.length = p.offset+d := by
  rw [ReferencePacket.bits,List.length_append,packetPrefix_length,List.length_ofFn]

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactDecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.RAMTape CellMacro.Generator

variable {K : Type} [DecidableEq K]

theorem at_src (s : Stacks K) {src dst : K} (hd : src ≠ dst) (i o b : List Bool) :
    bank s src dst i o b (.inl src) = i := by simp [bank, hd]

theorem at_dst (s : Stacks K) (src dst : K) (i o b : List Bool) :
    bank s src dst i o b (.inl dst) = o := by simp [bank, -Sum.elim_update_left]

theorem set_src (s : Stacks K) {src dst : K} (hd : src ≠ dst) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inl src) x = bank s src dst x o b := by
  funext p
  rcases p with k | u
  · by_cases h : k = src <;> by_cases j : k = dst <;> simp_all [bank, -Sum.elim_update_left]
  · simp [bank, -Sum.elim_update_left]

theorem set_dst (s : Stacks K) (src dst : K) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inl dst) x = bank s src dst i x b := by
  funext p
  rcases p with k | u
  · by_cases h : k = dst <;> simp [bank, h, -Sum.elim_update_left]
  · simp [bank, -Sum.elim_update_left]

theorem set_back (s : Stacks K) (src dst : K) (i o b x : List Bool) :
    Function.update (bank s src dst i o b) (.inr ()) x = bank s src dst i o x := by
  funext p
  rcases p with k | ⟨⟩ <;> simp [bank, -Sum.elim_update_left]

section

variable (s : Stacks K) {src dst : K} (hd : src ≠ dst)

local notation "M" => Routine.standalone (routine src dst)
local notation "B" => bank s src dst

include hd in
theorem scan (payload suffix out back : List Bool) :
    StackRuns M (3*payload.length) (some .tag) (B (frameBits payload ++ suffix) out back)
      (some .tag) (B (false :: suffix) out (payload.reverse ++ back)) := by
  induction payload generalizing back with
  | nil => exact .nil ..
  | cons bit rest ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*rest.length + 3 = 3*rest.length+1+1+1 by omega]
    simp only [frameBits, CellMacro.FieldDecoder.frame, List.cons_append, List.reverse_cons,
      List.append_assoc]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact ih _

include hd in
theorem zeros (pad : ℕ) (suffix out back : List Bool) :
    StackRuns M pad (some .padding) (B (List.replicate pad false ++ suffix) out back)
      (some .padding) (B suffix out back) := by
  induction pad with
  | zero => exact .nil ..
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact ih

theorem restore (back out : List Bool) :
    StackRuns M (2*back.length+1) (some .restore) (B [] out back) none
      (B [] (back.reverse ++ out) []) := by
  induction back generalizing out with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, List.reverse_nil, List.nil_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*bs.length+2+1 = (2*bs.length+1)+1+1 by omega]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact ih _

theorem startBank (s : Stacks K) (src dst : K) :
    (decode src dst).bank s = bank s src dst (s src) (s dst) [] := by
  simp [decode, bank, Fragment.bank]

/-- The decoder consumes the entire source, writes the payload in original order
and empties its scratch. All public stacks outside the two indicated ports retain
their original contents. The clock is exact, including the two empty-stack checks. -/
theorem decode_run {src dst : K} (different : src ≠ dst) (payload : List Bool) (pad : ℕ)
    (s : Stacks K) (input : s src = frameBits payload ++ List.replicate pad false)
    (empty : s dst = []) :
    (decode src dst).Runs (5*payload.length + pad + 3) s
      (Function.update (Function.update s src []) dst payload) := by
  have read := scan s different payload (List.replicate pad false) [] []
  rw [List.append_nil] at read
  have stop : StackRuns (routine src dst).standalone 1 (some .tag)
      (bank s src dst (false :: List.replicate pad false) [] payload.reverse) (some .padding)
      (bank s src dst (List.replicate pad false) [] payload.reverse) := by
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact .nil ..
  have padding := zeros s different pad [] [] payload.reverse
  rw [List.append_nil] at padding
  have done : StackRuns (routine src dst).standalone 1 (some .padding)
      (bank s src dst [] [] payload.reverse) (some .restore) (bank s src dst [] [] payload.reverse) := by
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp (disch := assumption) only [at_src, at_dst, set_src, set_dst, set_back, List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons, Option.elim_none, Option.elim_some, Option.map_none, Option.map_some])
    exact .nil ..
  have copy := restore s (src := src) (dst := dst) payload.reverse []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at copy
  have all := (((read.trans stop).trans padding).trans done).trans copy
  rw [show 5*payload.length+pad+3 = 3*payload.length+1+pad+1+(2*payload.length+1) by omega]
  change StackRuns (routine src dst).standalone _ _ ((decode src dst).bank s) _ _
  rw [startBank, input, empty]
  exact all

end

end RoutingISA.CompactFrame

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

/-- Loading a static binary word uses only unsigned returning operations. -/
theorem literal_unsigned (ds : List Bool) : (literal ds).unsigned = true ∧
    (literal ds).withoutAccept = true := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih => cases b <;> simp [literal,Code.unsigned,Code.withoutAccept,ih.1,ih.2]

/-- Installing any fixed table takes only unsigned ordinary word instructions
and always uses the enclosing table's final continuation. -/
theorem atField_unsigned (field : VPVNP.BurstRAM.Word 8) (xs : List ℕ) :
    (atField field xs).unsigned = true ∧ (atField field xs).withoutAccept = true := by
  have loop : (emitWords xs).unsigned = true ∧ (emitWords xs).withoutAccept = true := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a «as» ih => simp [emitWords,emitWord,Code.unsigned,Code.withoutAccept,
        (literal_unsigned (digits a)).1,(literal_unsigned (digits a)).2,ih.1,ih.2]
  simpa only [atField,readFrame,Code.block,Code.unsigned,Code.withoutAccept,Bool.true_and] using loop

end RoutingISA.Constants

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM Cube Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- The fixed initialization adds neither choices, signs, nor an early accept. -/
theorem install_unsigned (id : TableEntry n b h K s → ℕ) : (install id).unsigned=true ∧
    (install id).withoutAccept=true := by
  have t₀ := Constants.atField_unsigned 81 [0]
  have t₁ := Constants.atField_unsigned 82 [1]
  have tr := Constants.atField_unsigned 79 (recipes n b h K s)
  have ti := Constants.atField_unsigned 47 (ids id)
  simp only [install,Code.block,Code.unsigned,Code.withoutAccept,t₀.1,t₀.2,t₁.1,t₁.2,tr.1,tr.2,ti.1,ti.2,
    Bool.and_self,and_self]

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedRowSetupLiterals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube Cube.Tally Constants

/-- Literal synthesis preserves the sign and consumes no branch choices. -/
theorem parameters_unsigned (n b h K s : ℕ) : (parameters n b h K s).unsigned = true := by
  simp [parameters, Code.block, Code.unsigned, (literal_unsigned _).1]

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open CellMacro.Address (depth)

theorem wordIs_fitsAddr («as» : List NatExpr) (j d : ℕ) (h : ∀ a ∈ «as», depth a+1 ≤ d) :
    (wordIs «as» j).FitsAddr d := by
  induction «as» generalizing j with
  | nil => trivial
  | cons a «as» ih =>
    refine ⟨(Term.equal_fitsAddr ..).mpr ⟨h _ List.mem_cons_self,trivial⟩,
      ih _ (fun a ha => h _ (.tail _ ha))⟩

/-- A match uses the fixed-depth port formula with one stack-offset adjustment. -/
theorem selectTerm_fitsAddr (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) {d : ℕ}
    (hd : depth i+5 ≤ d) : (selectTerm off p w t i).FitsAddr d := by
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  simp [portExpr,Port.expr,depth]; omega

theorem rangeGen_fitsDepth (off copies : ℕ) (s : Port) (w t : ℕ) :
    (rangeGen off copies s w t).FitsDepth 8 3 := by
  refine ⟨by decide,by simp [depth],Term.guard_fitsDepth _ (Term.any_fitsAddr _ _ ?_) _⟩
  intro f hf
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
  exact selectTerm_fitsAddr _ _ _ _ _ (by decide)

theorem termGen_fitsDepth (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).FitsDepth 8 3 := by
  constructor
  · exact generator_fitsDepth _ _ _ _ (by decide) (selectTerm_fitsAddr _ _ _ _ _ (by decide)) (by decide)
  · apply Term.guard_fitsDepth
    split <;> simp [Term.FitsAddr,flagTerm,depth]

theorem routeGen_fitsDepth (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).FitsDepth 8 3 := by
  refine ⟨Term.guard_fitsDepth (.lit _) trivial _,by decide,by simp [depth],by decide,by simp [depth],by decide,by simp [depth],?_⟩
  apply Term.guard_fitsDepth
  simp only [laneTest,Term.implies,Term.FitsAddr,Term.equal_fitsAddr]
  refine ⟨⟨selectTerm_fitsAddr _ _ _ _ _ (by decide),?_⟩,?_,?_⟩ <;>
    simp [flagTerm,Term.FitsAddr,depth,portExpr,Port.expr]

/-- Three lexical branch/loop levels and eight arithmetic levels suffice for every
profile, regardless of the histogram, route count, repeated copies and wire offsets. -/
theorem profileGen_fitsDepth (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) : (profileGen base off copies s w hist routes).FitsDepth 8 3 := by
  refine ⟨rangeGen_fitsDepth .., sequence_fitsDepth _ ?_, sequence_fitsDepth _ ?_⟩
  · intro x hx; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact termGen_fitsDepth ..
  · intro x hx; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact routeGen_fitsDepth ..

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedVertexStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM Owned OwnedVertex

/-- The vertex row has an unsigned trace and keeps both routed stream cursors. -/
theorem vertexRow_frame (n : ℕ) : (vertexRow n).unsigned = true ∧ (vertexRow n).keeps 36 = true ∧
    (vertexRow n).keeps 37 = true := by
  obtain ⟨u,c36,c37⟩ := packetCandidate_frame n
  change ((packetCandidate n).unsigned && true) = true ∧
    ((packetCandidate n).keeps 36 && true) = true ∧ ((packetCandidate n).keeps 37 && true) = true
  simpa only [Bool.and_true] using And.intro u (And.intro c36 c37)

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

theorem rowPorts_inj : Function.Injective rowPorts := by
  intro a b h; cases a <;> cases b <;> simp_all [rowPorts]

theorem setDir (a e o r v : List Bool) :
    Function.update (work a e o r) (.inl .row) v = work v e o r := by
  funext i; cases i with
  | inl k => cases k <;> simp [work,io]
  | inr u => simp [work]

theorem setRow_C195 (a e o r v : List Bool) :
    Function.update (work a e o r) (.inr ()) v = work a e o v := by
  funext i
  cases i with
  | inl k => simp [work]
  | inr u => cases u; simp [work]

theorem iteration_run (handler : Fragment IO) (row rest env out emitted : List Bool)
    {t : ℕ} (h : handler.Runs t (io row env out) (io [] env (emitted.reverse ++ out))) :
    ∃ u ≤ 2*(7*row.length+10)+t, (iteration handler).Runs u
      (work (codeWord row ++ rest) env out []) (work rest env (emitted.reverse ++ out) []) := by
  obtain ⟨u, hu, split⟩ := Fragment.split_run (src := (Sum.inl IO.row : IO ⊕ Unit))
    (dst := Sum.inr ()) (by simp) (work (codeWord row ++ rest) env out []) row rest rfl rfl
  rw [setDir, setRow_C195] at split
  refine ⟨u+t, by omega, Fragment.runs_seq _ _ split ?_⟩
  apply handler.runs_mount rowPorts_inj h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro k hk
    rcases k with (k|u)
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · cases u; exact (hk .row rfl).elim

theorem scan_steps {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (Fragment.each (.inl .row) (iteration handler)).Runs d
        (work (records (rows.map payload)) env out [])
        (work [] env ((rows.flatMap emitted).reverse ++ out) []) := by
  induction rows generalizing out with
  | nil =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | cons a rows ih =>
    obtain ⟨t, ht, hr⟩ := h a List.mem_cons_self out
    obtain ⟨u, hu, run⟩ := iteration_run handler (payload a) (records (rows.map payload))
      env out (emitted a) hr
    obtain ⟨d, hd, next⟩ := ih ((emitted a).reverse ++ out) (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨1+u+d, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, records, List.flatMap_cons, List.reverse_append, List.append_assoc]
      apply Fragment.each_cons (u := work (records (rows.map payload)) env ((emitted a).reverse ++ out) [])
        (s := work (true :: (codeWord (payload a) ++ records (rows.map payload))) env out []) rfl _ next
      rwa [setDir]

/-- All sparse commands are passed to the dispatcher exactly once. The stream-processing
overhead is linear in the total encoded length, including for empty command lists. -/
theorem scan_run {α : Type} (handler : Fragment IO) (payload emitted : α → List Bool)
    (cost : α → ℕ) (env : List Bool) (rows : List α) (out : List Bool)
    (h : ∀ a ∈ rows, ∀ acc, ∃ t ≤ cost a, handler.Runs t (io (payload a) env acc)
      (io [] env ((emitted a).reverse ++ acc))) :
    ∃ d ≤ (rows.map (fun a => 2*(7*(payload a).length+10)+cost a+1)).sum+1,
      (scan handler).Runs d (io (records (rows.map payload)) env out)
        (io [] env ((rows.flatMap emitted).reverse ++ out)) := by
  obtain ⟨d, hd, run⟩ := scan_steps handler payload emitted cost env rows out h
  exact ⟨d,hd,Fragment.runs_hide run⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopCounter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Erasing costs at most twice the checked time of the binary stack clear program. -/
theorem erase_run (k : K) (s : Stacks K) :
    ∃ t ≤ 2*(2*(s k).length+1), (erase k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_clear k s)
  exact ⟨t,ht,runs_plain hr⟩

theorem stepEval (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 14*a.bits.length+42, Eval
      (.seq (increment (.inl k) (.inr false) (.inr true))
        (normalize (.inl k) (.inr false) (.inr true)))
      (Sum.elim s (fun _ : Bool => []))
      (Sum.elim (Function.update s k (a+1).bits) (fun _ : Bool => [])) t := by
  let v : Stacks (K ⊕ Bool) := Sum.elim s (fun _ => [])
  let mid := Function.update v (.inl k) (incrementWord a.bits)
  have clean {u : Stacks (K ⊕ Bool)} (h0 : u (.inr false) = []) (h1 : u (.inr true) = []) :
      Function.update (Function.update u (.inr false) []) (.inr true) [] = u := by
    have hc : Function.update u (.inr false) [] = u := Function.update_eq_self_iff.mpr h0.symm
    rw [hc]
    exact Function.update_eq_self_iff.mpr h1.symm
  obtain ⟨t,ht,hr⟩ := eval_increment (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) v
  have hu : v (.inl k) = a.bits := hs
  rw [hu, clean (by rfl) (by rfl)] at hr
  obtain ⟨d,hd,hn⟩ := eval_normalize (a := Sum.inl k) (tmp := Sum.inr false) (flag := Sum.inr true)
    (by simp) (by simp) (by simp) mid
  have hm : mid (.inl k) = incrementWord a.bits := Function.update_self ..
  rw [hm, clean (by rfl) (by rfl)] at hn
  have hnrm : normalizeWord (incrementWord a.bits) = (a+1).bits := by
    rw [normalizeWord_eq_bits, incrementWord_value, wordValue_bits]
  rw [hnrm] at hn
  have he : Function.update mid (.inl k) (a+1).bits = Sum.elim (Function.update s k (a+1).bits) (fun _ => []) := by
    dsimp only [mid]
    rw [Function.update_idem]
    funext i
    rcases i with (j|b)
    · change Function.update v (.inl k) (a+1).bits (.inl j) = Function.update s k (a+1).bits j
      by_cases h : j = k
      · subst j; simp
      · rw [Function.update_of_ne (fun he => h (Sum.inl.inj he)), Function.update_of_ne h]
        rfl
    · change Function.update v (.inl k) (a+1).bits (.inr b) = []
      rw [Function.update_of_ne (by simp)]
      rfl
  rw [he] at hn
  refine ⟨1+t+d, ?_, Eval.seq hr hn⟩
  rw [hu] at ht
  rw [hm] at hd
  have hg := incrementWord_length a.bits
  change t ≤ 7*a.bits.length+2*0+2*0+18 at ht
  change d ≤ 7*(incrementWord a.bits).length+2*0+2*0+16 at hd
  omega

/-- Increment works through arbitrarily many carry bits and canonicalizes the result. -/
theorem advance_run (k : K) (s : Stacks K) (a : ℕ) (hs : s k = a.bits) :
    ∃ t ≤ 2*(14*a.bits.length+42), (advance k).Runs t s (Function.update s k (a+1).bits) := by
  obtain ⟨t,ht,hr⟩ := stepEval k s a hs
  obtain ⟨d,hd,h⟩ := Structured.run hr
  exact ⟨d,hd.trans (Nat.mul_le_mul_left _ ht),h⟩

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellExpressionCall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage VPVNP.RAMTape

variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A × B → C}

theorem io_set_row (row env out newRow : List Bool) :
    Function.update (io row env out) IO.row newRow = io newRow env out := by
  funext k; cases k <;> rfl

theorem single_set {K : Type} [DecidableEq K] (k : K) (xs ys : List Bool) :
    Function.update (single k xs) k ys = single k ys := Function.update_idem ..

/-- Actual elementary steps, with empty private registers on both ends of the call. -/
theorem pairCall_run (p : Procedure (pairCode ca cb) cc f) (a : A) (b : B) (out : List Bool) :
    ∃ t ≤ (pairClock p).eval ((pairCode ca cb (a,b)).length+1),
      (pairCall p).Runs t (io (ca a) (cb b) out) (io (cc (f (a,b))) (cb b) out) := by
  let s₀ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (fun _ => [])
  let s₁ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (single p.input (cb b))
  let s₂ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.input (pairCode ca cb (a,b)))
  let s₃ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.output (cc (f (a,b))))
  let s₄ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (cc (f (a,b))) (cb b) out) (fun _ => [])
  obtain ⟨t₁, ht₁, h₁⟩ := Fragment.copyWord_run (src := Sum.inl IO.env) (dst := Sum.inr p.input)
    (by simp) s₀
  have e₁ : Function.update s₀ (.inr p.input) (s₀ (.inl .env)) = s₁ := Fragment.update_right ..
  rw [e₁] at h₁
  obtain ⟨t₂, ht₂, h₂⟩ := Fragment.prepend_run (src := Sum.inl IO.row) (dst := Sum.inr p.input)
    (by simp) s₁
  have e₂ : Function.update (Function.update s₁ (.inl .row) []) (.inr p.input)
      (codeWord (s₁ (.inl .row)) ++ s₁ (.inr p.input)) = s₂ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (codeWord (ca a) ++ single p.input (cb b) p.input) = _
    rw [Fragment.update_left, io_set_row, Fragment.update_right, single_self, single_set]
    rfl
  rw [e₂] at h₂
  obtain ⟨v, hv, h⟩ := p.correct (a,b)
  obtain ⟨t₃, ht₃, h₃⟩ := Structured.run h
  let call := Fragment.plain (Structured.lower p.program)
  have hcall : (call.mount Sum.inr).Runs t₃ s₂ s₃ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain h₃)
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₄, ht₄, h₄⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl IO.row)
    (by simp) s₃ rfl
  have e₄ : Function.update (Function.update s₃ (.inr p.output) []) (.inl .row) (s₃ (.inr p.output)) = s₄ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (single p.output (cc (f (a,b))) p.output) = _
    rw [Fragment.update_right, single_set, single_nil, Fragment.update_left, single_self, io_set_row]
  rw [e₄] at h₄
  refine ⟨t₁+(t₂+(t₃+t₄)), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁
    (Fragment.runs_seq _ _ h₂ (Fragment.runs_seq _ _ hcall h₄)))⟩
  change t₁ ≤ 2*(7*(cb b).length+2*0+7) at ht₁
  change t₂ ≤ 2*(6*(ca a).length+5) at ht₂
  change t₄ ≤ 2*(4*(single p.output (cc (f (a,b))) p.output).length+3) at ht₄
  rw [single_self] at ht₄
  have hsize := p.size (a,b)
  simp only [pairClock, TimeBound.eval_add, TimeBound.eval_mul, TimeBound.eval_variable,
    TimeBound.eval_numeral, pairCode_length] at *
  omega

/-- Evaluate the packed syntax tree in its original lexical environment. -/
theorem eval_run (d : ℕ) (e : CellSparse.NatExpr) (env : List ℕ) (out : List Bool)
    (hd : Address.depth e ≤ d) :
    ∃ t ≤ (evalClock d).eval ((Coding.code (Address.pack d e,env)).length+1),
      (eval d).Runs t (io (Coding.code (Address.pack d e)) (Coding.code env) out)
        (io (e.eval env).bits (Coding.code env) out) := by
  have h := pairCall_run (Address.machine d).choose (Address.pack d e) env out
  rw [Address.eval_pack e env hd] at h
  exact h

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateProcedure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.PrivateProcedure

open VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram

variable {K : Type} [DecidableEq K]

/-- All source derivations lower to native returning stack traces with exactly the original clock. -/
theorem lower_runs {p : Program K} {s u : Store K} {t : ℕ} (h : Runs p s u t) :
    (lower p).Runs t s u := by
  induction h with
  | skip s => exact Routine.runs_ret s
  | push s k b => exact Routine.runs_push k b s
  | seq _ _ ih₁ ih₂ => rw [Nat.add_comm]; exact FiniteRoutine.Runs.followedBy ih₁ ih₂
  | cases_nil hs _ ih => exact Routine.runs_popCase_empty _ _ _ _ hs ih
  | cases_false hs _ ih => exact Routine.runs_popCase_false _ _ _ _ hs ih
  | cases_true hs _ ih => exact Routine.runs_popCase_true _ _ _ _ hs ih
  | @loop_nil k p q s hs => exact Routine.Runs.popLoop_empty k (fun _ => true) (lower p).body (lower q).body hs
  | @loop_false k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_false_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂
  | @loop_true k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_true_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f : A → B}

/-- The private invocation executes the source trace and spends at most eight
steps per input and output symbol plus twelve boundary steps for the two moves. -/
theorem call_runs (p : Procedure ea eb f) (port : K) {x y : List Bool} {c : ℕ}
    (h : Runs p.program (singletonStore p.input x) (singletonStore p.output y) c)
    (s : Stacks K) (hs : s port = x) :
    ∃ t ≤ c+8*x.length+8*y.length+12, (call p port).Runs t s (Function.update s port y) := by
  let cleared := Function.update s port []
  let s₀ : Stacks (K ⊕ p.K) := Sum.elim s (fun _ => [])
  let s₁ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.input x)
  let s₂ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.output y)
  let s₃ : Stacks (K ⊕ p.K) := Sum.elim (Function.update s port y) (fun _ => [])
  obtain ⟨t₁,ht₁,h₁⟩ := Fragment.moveWord_run (src := Sum.inl port) (dst := Sum.inr p.input) (by simp) s₀ rfl
  have e₁ : Function.update (Function.update s₀ (.inl port) []) (.inr p.input) (s₀ (.inl port)) = s₁ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (s port) = _
    rw [Fragment.update_left,Fragment.update_right,hs]
    rfl
  rw [e₁] at h₁
  let body := Fragment.plain (lower p.program)
  have h₂ : (body.mount Sum.inr).Runs c s₁ s₂ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain (lower_runs h))
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₃,ht₃,h₃⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl port) (by simp) s₂
    (Function.update_self ..)
  have hy : s₂ (.inr p.output) = y := by
    change singletonStore p.output y p.output = y
    rw [singletonStore,Function.update_self]
  have e₃ : Function.update (Function.update s₂ (.inr p.output) []) (.inl port) (s₂ (.inr p.output)) = s₃ := by
    rw [hy]
    dsimp only [s₂,s₃,cleared,singletonStore]
    rw [Fragment.update_right, Function.update_idem, Function.update_eq_self, Fragment.update_left, Function.update_idem]
  rw [e₃] at h₃
  refine ⟨t₁+(c+t₃), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁ (Fragment.runs_seq _ _ h₂ h₃))⟩
  change t₁ ≤ 2*(4*(s port).length+3) at ht₁
  rw [hs] at ht₁
  rw [hy] at ht₃
  omega

end CellMacro.Generator.PrivateProcedure

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedStageInverse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- The entire addressed setup and singleton row have native tags. -/
theorem singleStage_nativeOnly (n : ℕ) : (singleStage n).nativeOnly = true := by
  have setup : OwnedRowSetup.single.nativeOnly = true := by decide
  have candidate := (singleCandidate n).nativeOnly_of_unsigned (singleCandidate_frame n).1
  have body : scatterSingle.nativeOnly = true := by decide
  simp only [singleStage,rowLoop,Code.nativeOnly,setup,candidate,body,Bool.and_self]

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEpochTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

variable {D k b : ℕ} {P Team Team' Param Gadget : Type} [Fintype Team] [Fintype Team']
    [Fintype Param] {bits : P → ℕ} {N : Network D P bits}
    {tags : N.Tables (Entry Param Gadget)}

namespace PowerWords

/-- Renumbering the batch labels does not change a single polynomial factor. -/
noncomputable def relabel (w : PowerWords Team Param Gadget b N tags) (batch : Team' ≃ Team) :
    PowerWords Team' Param Gadget b N tags where
  site s := w.site (batch s.1, s.2)
  selected v z x s := w.selected v z x (batch s.1,s.2)
  located v z x s h := w.located v z x (batch s.1,s.2) h
  exact v z x := by
    refine (w.exact v z x).trans ?_
    exact Fintype.sum_equiv (batch.symm.prodCongr (Equiv.refl (Param × Fin b))) _ _
      (fun s => by simp [slotPower])

/-- At a subdivision vertex, only the retained original sites read a
power word. Every new site is an equality check with zero exponents. -/
noncomputable def subdivide (w : PowerWords Team Param Gadget b N tags) (routes : Network.WireRoutes N) :
    PowerWords Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site s := Sum.inl (w.site s)
  selected := by
    rintro (old | new) z x s
    · exact decide (N.subdivideTables routes
        (fun v a y => if w.selected v a y s then (1 : ℕ) else 0) (.inl old) z x ≠ 0)
    · exact false
  located v z x s h := by
    rcases v with old | new
    · change decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0) = true at h
      have pass (bit : Bool) : decide ((if bit then (1:ℕ) else 0) ≠ 0) = true → bit = true := by
        cases bit <;> simp
      exact congrArg Sum.inl (w.located old _ _ s (pass _ h))
    · contradiction
  exact v z x := by
    rcases v with old | new
    · refine (w.exact old _ _).trans ?_
      apply Finset.sum_congr rfl
      intro s _
      change slotPower s (w.selected old _ _ s) =
        slotPower s (decide ((if w.selected old _ _ s then (1:ℕ) else 0) ≠ 0))
      cases w.selected old _ _ s <;> rfl
    · change (counters (if _ then (1 : Entry Param Gadget) else 0)).1 = ∑ s, slotPower s false
      rw [guard_noPower]
      simp

end PowerWords

namespace Tracked

/-- Install the actual initial subdivision used by the physical epoch. -/
noncomputable def subdivide (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N) :
    Tracked Team Param Gadget b (N.subdivide routes) :=
  ⟨N.subdivideTables routes t.tags, t.words.subdivide routes⟩

/-- Subdivision commutes with interpretation, including at all added Boolean guards. -/
theorem subdivide_tensor {E : Type*} [CommSemiring E]
    (t : Tracked Team Param Gadget b N) (routes : Network.WireRoutes N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.subdivide routes).valued values).tensor x = (t.valued values).tensor x := by
  refine Eq.trans ?_ (N.value_subdivide routes (t.valued values).table x)
  apply congrArg (fun T : (N.subdivide routes).Tables (MvPolynomial Param E) => (N.subdivide routes).value T x)
  funext v z y
  rcases v with old | new
  · rfl
  · change interpret values (if _ then 1 else 0) = (if _ then 1 else 0)
    split <;> simp_all

variable {steps : ℕ} {M : Network D (Port k P steps) (width bits k steps)}

/-- The flat child numbering of the public input and output fields. Sites
and internal wires are identical, so only the external slot reads change. -/
noncomputable def flat (t : Tracked Team Param Gadget b M) :
    Tracked Team Param Gadget b (flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).layout := by
  let selected := (flattenPack steps (⟨M,t.words.selected⟩ : Pack D _ _ (PowerSlot Team Param b → Bool))).table
  exact ⟨(flattenPack steps (⟨M,t.tags⟩ : Pack D _ _ (Entry Param Gadget))).table,
    ⟨t.words.site, selected, fun v _ _ w h => t.words.located v _ _ w h, fun v _ _ => t.words.exact v _ _⟩⟩

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketSiteTail
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

/-- The padded literal holds the box at the front and the separate unary-position
description at a fixed publicly known offset. -/
def siteWithTally {description : ℕ} (width capacity : ℕ) (fs : List Factor)
    (tally : List Bool) (b : Fin description) : Bool :=
  if b.val < width+capacity then siteString width fs b else (tally[b.val-(width+capacity)]?).getD false

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGuardedObservations
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- Complete observed list for a private assignment whose public rows pass.
Subtotal words are checked separately against this list. -/
noncomputable def Directory.guardedObservations (D : Directory) (bank : ℕ → Bool) :
    Option (List (Bool × Option ℕ)) :=
  if ∀ r ∈ D.records, r.Valid D.boxes bank then D.observations bank else none

theorem Directory.guarded_some {D : Directory} {bank : ℕ → Bool} {os : List (Bool × Option ℕ)} :
    D.guardedObservations bank = some os ↔ (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ D.observations bank=some os := by
  classical
  unfold guardedObservations
  split_ifs <;> simp_all

theorem Directory.SignFree.weight_guarded {D : Directory} (h : D.SignFree) (bank : ℕ → Bool) :
    D.weight bank = if ∃ os, D.guardedObservations bank = some os ∧ countsValid bank D.reportedCounts os then 1 else 0 := by
  rw [h.weight_eq]
  congr 1
  apply propext
  simp only [Directory.guarded_some]
  constructor <;> rintro ⟨os,hs⟩
  · exact ⟨os,⟨hs.2.1,hs.1⟩,hs.2.2⟩
  · exact ⟨os,hs.1.2,hs.1.1,hs.2⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

namespace Storage

variable {N M L : Network D P bits}

variable (s : Storage N M)

/-- Relabel each local incidence by the actual stored edge. Both endpoints
continue to read the same bit position. -/
def tables {R : Type*} (T : N.Tables R) : M.Tables R := fun v z x =>
  T (s.site.symm v)
    (fun e j => z ⟨s.edge e.val, e.property.imp
      (fun h => (s.src e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))
      (fun h => (s.dst e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))⟩
      (Fin.cast (s.width e.val).symm j))
    (fun p => x ⟨p.val, (s.attach p.val).trans
      ((congrArg s.site p.property).trans (s.site.apply_symm_apply v))⟩)

/-- Restricting a complete stored assignment reads the original site on
the corresponding old assignment. -/
theorem read {R : Type*} (T : N.Tables R) (a : M.Assignment) (x : Ports bits) (v : M.Site) :
    M.read (s.tables T) a x v = N.read T (s.assignment a) x (s.site.symm v) := by
  unfold Network.read tables
  congr 1
  funext e j
  exact (s.bit a e.val j).symm

/-- Tensor preservation for *every* family of local tables, with the same
external ports and the exact finite sum over cable words. -/
theorem value {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    M.value (s.tables T) x = N.value T x := by
  unfold Network.value
  refine Fintype.sum_equiv s.assignment _ _ fun a => ?_
  exact Fintype.prod_equiv s.site.symm _ _ fun v => s.read T a x v

/-- Reading a stored power bit uses the renumbered host of that same
original unary factor. -/
def words {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    {tags : N.Tables (Entry Param Gadget)} (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b M (s.tables tags) where
  site i := s.site (w.site i)
  selected := s.tables w.selected
  located v _ _ i h := (congrArg s.site (w.located (s.site.symm v) _ _ i h)).trans
    (s.site.apply_symm_apply v)
  exact v _ _ := w.exact (s.site.symm v) _ _

section TrackedStorage

variable {P : Type} {bits : P → ℕ} {N M : Network D P bits} (s : Storage N M)
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Store the conditioned factors and the original unary positions together
on precisely the same saved layout. -/
def tracked (t : Tracked Team Param Gadget b N) : Tracked Team Param Gadget b M :=
  ⟨s.tables t.tags, s.words t.words⟩

/-- Every interpretation of a stored conditioned pack gives the original
contraction for each exterior bit assignment. -/
theorem tracked_tensor {E : Type*} [CommSemiring E] (t : Tracked Team Param Gadget b N)
    (values : Gadget → E) (x : Ports bits) :
    ((s.tracked t).valued values).tensor x = (t.valued values).tensor x :=
  s.value (fun v z p => interpret values (t.tags v z p)) x

end TrackedStorage
end Storage

universe u

open Shortening.Adaptive

variable {m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTaggedHistory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}

/-- Give each physical leaf its own fine private table, even when its public
layout and scalar field state coincide with those of another leaf. -/
def Inputs (leaf : A 0 → Network D P bits) (Team Param Gadget : Type)
    [Fintype Team] [Fintype Param] (exp : ℕ) :
    (n : ℕ) → Leaves k (A 0) n → Type
  | 0, a => Tracked Team Param Gadget exp (leaf a)
  | n+1, a => (i : Fin k) → Inputs leaf Team Param Gadget exp n (a i)

/-- Product of all conditioned original leaf tensors. -/
noncomputable def inputValue (leaf : A 0 → Network D P bits) (values : Gadget → E) :
    (n : ℕ) → (a : Leaves k (A 0) n) → Inputs leaf Team Param Gadget exp n a →
      Ports (width bits k n) → MvPolynomial Param E
  | 0, _, t, x => (t.valued values).tensor x
  | n+1, a, t, x => ∏ i, inputValue leaf values n (a i) (t i) (fun p => x (i,p))

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (pos : e.Entry → Gadget)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveFiber
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open TeamContraction Routing
open scoped BigOperators Classical

variable {I A : Type*} [Fintype I] [AddCommMonoid A] {d : ℕ}

/-- The actual assigned-path type can depend on all raw guessed pin bits.
Rejected binary pins have zero residue contribution, while every encoded
index keeps precisely its own assigned paths. -/
theorem PinCodec.sum_decode_paths (codec : PinCodec I d) (Path : (Fin d → Bool) → Type*)
    [∀ b, Fintype (Path b)] (value : ∀ b, Path b → I → A) :
    (∑ b, ∑ a : Path b, (codec.decode b).elim 0 (value b a)) =
      ∑ i, ∑ a : Path (codec.encode i), value (codec.encode i) a i := by
  let f := fun i => ∑ a : Path (codec.encode i), value (codec.encode i) a i
  refine Eq.trans ?_ (codec.sum_decode f)
  apply Finset.sum_congr rfl
  intro b _
  cases h : codec.decode b with
  | none => simp
  | some i =>
    have eq := (codec.decode_eq_some b i).mp h
    subst b
    rfl

namespace PositiveFiber

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (live : Fin d → Bool) (codec : PinCodec I d)
    (Path : (Fin d → Bool) → Type*) [∀ b, Fintype (Path b)]
    (layout : ∀ b, Path b → WireLayout (R+1) r link)
    (banks : ∀ b a ext, WireSnapshots G live ext (layout b a) w)
    (fixed : ∀ b, Path b → Block (R+1))
    (header : ∀ b a, Fin (layout b a).header → Bool)
    (high payload : ∀ b, Path b → Fin (R+1) → Fin (R+1) → ℕ → Bool)

end PositiveFiber
end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSpecializedChart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)

omit [Fintype ι] in
/-- The finite chart's shortening entries satisfy every integral relation in
the reference field. They occupy the first block of the shared scalar advice. -/
theorem AdvisedBranch.preserves_paid (f : MvPolynomial G.Entry ℤ)
    (h : eval₂Hom (Int.castRingHom K) G.entry f = 0) :
    eval₂Hom (Int.castRingHom chart.E) (chart.gadgets ∘ Sum.inl) f = 0 := by
  have hf := chart.preserves_tables (rename (Sum.inl : G.Entry → G.Entry ⊕ ι) f)
  simpa [AdvisedBranch.gadgets, eval₂Hom_rename, Function.comp_def, h] using hf

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalOuterReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Outer

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

universe u

variable {D K b : ℕ} {P Team Param Gadget Hidden E : Type} [Fintype Team] [Fintype Param]
    [Fintype Hidden] [Field E] {bits : P → ℕ} {A : ℕ → Type u}
    (layout : ∀ n, A n → Network D (Port K P n) (width bits K n))
    (bottom : A 0) (epoch : ∀ n, (Fin K → A n) → ProfileSum (A (n+1)))

/-- Row-major enumeration of the original batches after these packing stages. -/
local instance {n : ℕ} : Fintype (Port K Team n) := Replay.batchFinite K Team n

/-- The local evaluator for one actual site epoch, with a separate
conditioned tagged table for every child. `SiteReplay.term` supplies this
map on the geometric execution and its attained profile index. -/
abbrev Advance :=
  ∀ n (child : Fin K → A n),
    (∀ i, Tracked (Port K Team n) Param Gadget b (layout n (child i))) →
    (q : (epoch n child).Index) →
      Tracked (Port K Team (n+1)) Param Gadget b (layout (n+1) ((epoch n child).term q))

variable (base : Hidden → Tracked Team Param Gadget b (layout 0 bottom))
    (advance : Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := b) layout epoch)

/-- Replay the very same public epoch index used by the packing procedure.
The independently supplied bottom private strings are indexed row-major. -/
noncomputable def term : (n : ℕ) → (Fin (K^n) → Hidden) →
    (q : (packHistory bottom epoch n).Index) →
      Tracked (Port K Team n) Param Gadget b (layout n ((packHistory bottom epoch n).term q))
  | 0, z, _ => base (z 0)
  | n+1, z, q =>
    let h := packHistory bottom epoch n
    let child := fun i : Fin K => h.term (q.1 i)
    let tagged := fun i : Fin K => term n (fun j => z (copyIndex K n (i,j))) (q.1 i)
    advance n child tagged q.2

omit [Fintype Hidden] in
/-- The product over the conditioned inputs is the sum over exactly the
public profile histories returned by the recursive outer packing procedure. -/
theorem sum_terms (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (z : Fin (K^n) → Hidden) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ((base (z i)).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  induction n with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => ((base (z i)).valued values).tensor (fun p => x (i,p)))).trans
      (Fintype.sum_unique (fun _ : PUnit => ((base (z 0)).valued values).tensor (fun p => x (0,p)))).symm
  | succ n ih =>
    let h := packHistory bottom epoch n
    let val := fun i : Fin (K^(n+1)) => ((base (z i)).valued values).tensor (fun p => x (i,p))
    have flat := (copyIndex K n).prod_comp val
    rw [Fintype.prod_prod_type] at flat
    refine flat.symm.trans ?_
    let z' := fun (i : Fin K) (j : Fin (K^n)) => z (copyIndex K n (i,j))
    let x' := fun (i : Fin K) (p : Fin (K^n) × P) => x (copyIndex K n (i,p.1),p.2)
    trans ∏ i : Fin K, ∑ q : h.Index,
      ((term layout bottom epoch base advance n (z' i) q).valued values).tensor (nestedPorts bits K n (x' i))
    · exact Finset.prod_congr rfl fun i _ => ih (by omega) (z' i) (x' i)
    rw [Fintype.prod_sum]
    change _ = ∑ q : Σ c : Fin K → h.Index, (epoch n (fun i => h.term (c i))).Index, _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact exact n (by omega) (fun i => h.term (c i))
      (fun i => term layout bottom epoch base advance n (z' i) (c i)) (nestedPorts bits K (n+1) x)

/-- Sum over all fine inputs as well, commuting the finite hidden choices
past the public profile enumeration. This order matches a processor that
chooses the common public history before reading private cell factors. -/
theorem sum_private_and_public (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z : Fin (K^n) → Hidden, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  rw [Fintype.prod_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => sum_terms layout bottom epoch base advance values top exact n hn z x

end Diagonal.CellEntries.Outer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalGridInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction ParseBatch.Prewire

variable {R r t pins link inner n V : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1)

/-- Encoding an outer group and a bottom copy recovers the very same grouped
word and lane used by the copy's native external reader. -/
theorem groupedLane_copy (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
    groupedLane G V hV groups copies h ((teamBlocks groups copies h).symm (u,i),p) =
      ⟨(u,a.1),a.2⟩ := by
  let e := teamBlocks groups copies h
  let f (t : Fin groups × Fin copies) :=
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (t.2,p)
    (⟨(t.1,a.1),a.2⟩ : (Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)))
  exact congrArg f (e.apply_symm_apply (u,i))

/-- Reading any bottom pack after extending the whole physical input recovers
the individual bits assigned to the teams in that pack. -/
theorem grouped_read (x : Ports (fun _ : PublicPort R r (G.program.length+t) link => 1))
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h) x
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = x ((teamBlocks groups copies h).symm (u,i),p) 0 := by
  let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
  let z := FineView.extend (groupedLane G V hV groups copies h) x
  let bit (y : Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)) := z y.1 y.2
  change bit ⟨(u,a.1),a.2⟩ = _
  rw [← groupedLane_copy G hV groups copies h u i p]
  exact FineView.extend_lane _ x _

/-- The copy selected by an outer pack and bottom-slice number sees precisely
the true prewired processor bit on the given shared exterior assignment and pin. -/
theorem grouped_publicBits (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h)
      (fun p _ => publicBits G p.1 pin ext p.2)
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = publicBits G ((teamBlocks groups copies h).symm (u,i)) pin ext p :=
  grouped_read G hV groups copies h _ u i p

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenTotalPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped BigOperators Classical

variable {D : ℕ} {P T : Type*} [Fintype P] [Fintype T] {bits : P → ℕ}
    {N : Network D P bits}

/-- Each box's scalar payload is charged by the expanded records in its
actual host tile. The sum over the physical sites is at most the number of
tiles times the measured per-tile record ceiling. -/
theorem payload_sum_le_tiles (prior payload : N.Site → ℕ) (address : N.Site → T) (cap : ℕ)
    (measured : ∀ t, localRecords N true prior payload (fun v => address v = t) ≤ cap) :
    ∑ v, payload v ≤ Fintype.card T * cap := by
  classical
  have tile (t : T) : (∑ v : {v : N.Site // address v = t}, payload v.val) ≤ cap := by
    have boxes : testedWidth payload (fun v => address v = t) ≤
        testedWidth (fun v => boxCost true (prior v) (payload v)) (fun v => address v = t) := by
      unfold testedWidth
      apply Finset.sum_le_sum
      intro v _
      split
      · simp [boxCost, recordCost]
        omega
      · simp
    have loc := measured t
    unfold localRecords at loc
    have ht : testedWidth payload (fun v => address v = t) ≤ cap := by omega
    unfold testedWidth at ht
    rw [←Finset.sum_filter] at ht
    have eq := Finset.sum_subtype (F := inferInstance) (p := fun v : N.Site => address v = t)
      (Finset.univ.filter (fun v => address v = t)) (fun v => by simp) payload
    exact eq ▸ ht
  rw [←Fintype.sum_fiberwise address payload]
  calc
    _ ≤ ∑ _ : T, cap := Finset.sum_le_sum fun t _ => tile t
    _ = _ := by simp

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBottomScalarCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Packing
open scoped Classical

variable {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Empty scalar multiplicities are preserved when the tagged tables are
installed through equality of their physical layouts. -/
theorem cast_no_gadgets (t : Tracked Team Param Gadget exp N) (eqn : N = M)
    (empty : ∀ v a x, (counters (t.tags v a x)).2 = 0) :
    ∀ v a x, (counters ((t.castLayout eqn).tags v a x)).2 = 0 := by
  cases eqn
  exact empty

variable {H A : Type} {N : Network D P (fun _ => 1)} (width : A → ℕ)
    (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Concatenating copies and grouping the external tile words introduces
only existing factors and keeps every scalar multiplicity at zero. -/
theorem grouped_no_gadgets {copies : ℕ} (z : Fin copies → H)
    (empty : ∀ j v a x, (counters ((base j).tags v a x)).2 = 0)
    (v a x) : (counters ((groupedCopies width lane owner aligned base z).tags v a x)).2 = 0 :=
  repeat_no_gadgets (fun i => (base (z i)).tags) (fun i => empty (z i)) v a _

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch.Prewire
open Diagonal.ExternalSew.GridHosts
open scoped Classical

variable {D q depth R r t pins link inner n g copies : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The named grouped, routed seed checker contains precisely zero gadget
ID occurrences on every private assignment and every incident wire word. -/
theorem bundle_no_gadgets (z : Fin copies → W.Hidden position) (v a x) :
    (counters ((W.bundle (Gadget := Gadget) position copies z).tags v a x)).2 = 0 := by
  apply Tracked.grouped_no_gadgets
  intro j
  exact Tracked.cast_no_gadgets ⟨W.seedTags (Gadget := Gadget) position j,W.seedWords position j⟩
    (W.seedGrid_eq position) (W.seed_no_gadgets position j)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedReaderArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM ResidueEntryInput TeamContraction.ProcessorSlots

/-- The matrix circuit's advised addresses are the same real row and column
arrays as the raw pin preparation, and the fixed output of the aligned tally. -/
noncomputable def Layout.readerPlacement {w : ℕ} (l : Layout) (A : StartupArena) (u v k raw team subt : ℕ)
    (old : Fin 81 → Word w) : Diagonal.ReaderPlacement w :=
  Diagonal.ReaderPlacement.inArena A (l.valuation w) (l.entry w u v k) l.tallyBits
    (l.extension raw team subt old)

end RoutingISA.SignedTaskArena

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

/-- The preselected ordinary words for the seven-word demand and routing
directories, private calls, and physical residue-entry bank. All remaining
ordinary operands are initialized by the existing signed site-data encoder. -/
noncomputable def Layout.ordinary {w : ℕ} (l : Layout) (A : StartupArena)
    (cable plan u v k : ℕ) (old : Arg → Word w) (j : Arg) : Word w :=
  let own := l.bootOperand A.frame j.val
  let value := own.orElse fun _ => match j.val with
    | 7 => some cable | 8 => some l.cube.cables | 9 => some A.next | 10 => some 0
    | 11 => some plan | 12 => some l.cube.cells | 20 => some (l.entry w u v k) | _ => none
  value.elim (old j) (TeamTapeInputEmit.word w)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

variable {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r w pin : ℕ} (reader : ChosenReader chart (R+1) r w w w pin)

local notation "queryWords" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size) pin w (G.Entry ⊕ ι))
local notation "guessWords" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size)) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

/-- The reader's valuation, six-word gate program, and serialized totals share
the actual task's memory. Its extended frame names this team and uses the full
hardware word for each subtotal in the common header. -/
noncomputable def ChosenReader.frozenTaskPlacement (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w) : ReaderPlacement w :=
  task.readerPlacement initial queryWords guessWords reader.gates
    (rawAddress initial task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap)
    team.val w old

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedDeploymentBase
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Packing.RoutingOutputs
open PackedHistoryCircuit
open FieldProcessor (Scale freeWidth)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

variable {D m : ℕ} {F K : Type} [Field F] [Field K] (paid : PaidIdentity F D m) (cube : FixedCube K)
    {n R r w ec : ℕ} {α ξ : ℝ}
    (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
      64 32 α ξ r n R w ec)
    (A : StartupArena) (task : SignedTaskArena.Layout) (origin inputs guesses gates : ℕ)
local notation "siteProgram" => Code.program (signedProgram (cube.cubeID paid))
local notation "lib" => siteLibrary SparseExterior.driver
local notation "clockMark" => fun _ : Fin 8 => some false

/-- Every team starts with the original fixed timed program, its true input
and gate ranges, empty registers, and the same reserved geometry output.
The startup literal subsequently supplies each team's field and reference packet. -/
noncomputable def FixedCube.signedTaskData :
    SiteData R r 64 32 w (freeWidth (cube.signedSiteProgram paid) α 32 64 r w n) :=
  TimedProcessor.scaleData siteProgram lib clockMark geo
    (fun _ => task.ordinary A origin 0 inputs guesses gates (fun _ => 0))
    (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

end Diagonal

end BorderVNP
end Computability
end OAI

end


