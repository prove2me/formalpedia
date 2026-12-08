-- Prove2me | Definitions.hex_92.hex_51.Def_BorderRealization433D03
-- name    : BorderRealization433D03
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:26:27.164797+00:00
-- url     : https://prove2.me/theorems/92519785-d065-511e-931f-cce07cdfca30
-- title:
--   Routed tally rows and their memory addresses
-- statement:
--   These definitions place a tally into rows assigned to physical owners. An arena describes the corresponding memory frames and when the addresses fit. The call trace records the cost of reading the rows. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalTallyRAMArena.lean

import Mathlib
import Definitions.hex_e3.hex_25.Def_BorderRealization433D02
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
-- OAI.Computability.BorderVNP.ShortenNetworkCut
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

variable {R : Type*} [CommSemiring R]

theorem sum_cutEquality (S : Finset N.Edge) (f : Ports (N.cutWidths S) → R) :
    (∑ s, f s * N.cutEquality S s) = ∑ a, f (N.doubled S a) := by
  let half := (e : ↥S) → Fin (N.width e.val) → Bool
  let split : Ports (N.cutWidths S) ≃ half × half :=
    Equiv.sumPiEquivProdPi (fun i : N.CutPorts S => Fin (N.cutWidths S i) → Bool)
  calc
    _ = ∑ q, f (split.symm q) * (if q.1 = q.2 then 1 else 0) :=
      Fintype.sum_equiv split _ _ fun s => by
        rw [split.symm_apply_apply]
        have hcond : ((fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e))) ↔
            (split s).1 = (split s).2 := Iff.rfl
        by_cases h : (split s).1 = (split s).2
        · simp only [cutEquality, ite_eq_left h, ite_eq_left (hcond.mpr h)]
        · simp only [cutEquality, ite_eq_right h, ite_eq_right (fun he => h (hcond.mp he))]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp
        apply congrArg f
        funext i
        cases i <;> rfl
      · intro b _ hne
        simp [Ne.symm hne]
      · simp

/-- Equality on all selected cable ends contracts to exactly one shared
assignment per cable in the original graph. -/
theorem value_cut (S : Finset N.Edge) (table : N.Tables R) (x : Ports bits) :
    N.value table x =
      ∑ s, (N.cut S).value (N.cutTables S table) (joinedPorts x s) * N.cutEquality S s := by
  rw [N.sum_cutEquality S]
  let split : N.Assignment ≃ (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment :=
    Equiv.piEquivPiSubtypeProd (fun e : N.Edge => e ∈ S) (fun e => Fin (N.width e) → Bool)
  let weight := fun (a : (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment) =>
    ∏ v, (N.cut S).read (N.cutTables S table) a.2 (joinedPorts x (N.doubled S a.1)) v
  calc
    _ = ∑ a, weight a := by
      unfold Network.value
      refine Fintype.sum_equiv split _ weight ?_
      intro a
      apply Finset.prod_congr rfl
      intro v _
      change table v _ _ = table v _ _
      congr 1
      funext e
      by_cases he : e.val ∈ S
      · by_cases hs : N.src e.val = v <;> simp [he, hs, joinedPorts, doubled, split] <;> rfl
      · simp [he, split]; rfl
    _ = _ := Fintype.sum_prod_type weight

/-- Replacing any finite set of cables of a finite pack by a joint profile
identity preserves its full tensor on every old external assignment. -/
theorem value_replace {J : Type*} [Fintype J] (S : Finset N.Edge) (table : N.Tables R)
    (profile : J → Network D (N.CutPorts S) (N.cutWidths S))
    (entry : ∀ j, (profile j).Tables R)
    (identity : ∀ s, N.cutEquality S s = ∑ j, (profile j).value (entry j) s)
    (x : Ports bits) :
    N.value table x = ∑ j, ((N.cut S).sew (profile j)).value
      ((N.cut S).sewTables (profile j) (N.cutTables S table) (entry j)) x := by
  rw [N.value_cut S table]
  simp only [identity, value_sew, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

end Crossing.Network

end BorderVNP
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

theorem FiniteRoutine.runs_ofStackCode_framed [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : StackRuns src t entry small exit out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (ofStackCode src ports entry normal).Runs t s u := by
  have hrun := runs_ofStackCode hp he hx hs s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CrossingProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open scoped BigOperators
variable {D m : ℕ} {K : Type*} [Field K]

/-- Each profile realizes the sum over all ordered words with that histogram. -/
theorem profile_value (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).value (e.profileTables j p first) x =
      ∑ word : Fin j → Fin e.count with Profile.histogram word = p,
        ∏ i, (e.net (word i)).value (e.table (word i)) (Profile.externalBlock x i) :=
  Profile.network_value e.net antipodalPosition terminal_ball p first e.table x

/-- Summing the profile contractions gives exactly the widened antipodal tensor. -/
theorem profile_sum (e : PaidIdentity K D m) (j : ℕ) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (∑ p ∈ Finset.univ.image (@Profile.histogram e.count j),
      (e.profile j p).value (e.profileTables j p first) x) = antipodalTensor K D (j*m) x := by
  classical
  simp_rw [e.profile_value]
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi)]
  rw [antipodalTensor_bundle]
  simp_rw [e.identity, Fintype.prod_sum]
  rfl

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPaidReplacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m j : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget : Type*} [Field E]

/-- Interpret every local counter record as a parameter-ring polynomial. -/
noncomputable def interpretPack (values : Gadget → E) (p : Pack D P bits (Entry Param Gadget)) :
    Pack D P bits (MvPolynomial Param E) :=
  ⟨p.layout, fun v a x => interpret values (p.table v a x)⟩

/-- Local profile tables retain the *one-copy entry addresses*, even when
many equal entries occur or an entry happens to vanish after specialization. -/
noncomputable def profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) :
    (e.profile j p).Tables (Entry Param Gadget) :=
  Profile.tables e.net antipodalPosition
    (fun v => by obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]) j p first
    (fun a v z x => gadget (position ⟨a,v,z,x⟩))

/-- The interpreted tagged profile is the original field-valued profile
extended as constants to the polynomial ring. -/
theorem interpret_profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) (v : (e.profile j p).Site) (z x) :
    interpret values (profileTags (Param := Param) e position j p first v z x) =
      C (e.profileTables j p first v z x) := by
  let bound (v : Fin D × Bool) : ‖antipodalPosition v‖ ≤ 1 := by
    obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]
  let tags (a) : (e.net a).Tables (Entry Param Gadget) := fun v z x => gadget (position ⟨a,v,z,x⟩)
  have h₁ := Profile.map_tables e.net antipodalPosition bound j p first tags
    (interpret values) v z x
  have h₂ := Profile.map_tables e.net antipodalPosition bound j p first e.table
    (C : E →+* MvPolynomial Param E).toMonoidWithZeroHom v z x
  refine h₁.trans (?_ : _ = _)
  apply Eq.trans _ h₂.symm
  have he (a) (v : (e.net a).Site) (z x) :
      interpret values (tags a v z x) = C (e.table a v z x) := by
    change interpret values (gadget (position ⟨a,v,z,x⟩)) = _
    rw [interpret_gadget, lookup]; rfl
  simp only [he]
  rfl

end Diagonal.CellEntries

end BorderVNP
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

theorem cleanup_exact [DecidableEq K] (ks : List K) (hd : ks.Nodup) (s : Stacks K) :
    (cleanup ks).Runs ((ks.map fun i => (s i).length).sum + ks.length + 1) s (erased ks s) := by
  induction ks generalizing s with
  | nil =>
    have h : erased [] s = s := by funext j; simp [erased]
    rw [h]
    exact Routine.runs_ret s
  | cons i ks ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hd
    have lengths : (ks.map fun j => ((Function.update s i []) j).length) =
        (ks.map fun j => (s j).length) := by
      apply List.map_congr_left
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_of_ne hji]
    have bank : erased ks (Function.update s i []) = erased (i :: ks) s := by
      funext j
      by_cases hji : j = i <;> by_cases hj : j ∈ ks <;> simp [erased, hji, hj]
    have tail := ih hd (Function.update s i [])
    rw [lengths, bank] at tail
    simpa only [cleanup, List.map_cons, List.sum_cons, List.length_cons, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using (clear_runs i s).followedBy tail

/-- Cleanup of a finite named bank has the same exact cost as cleanup in numerical order. -/
theorem all_runs [Fintype K] [DecidableEq K] (s : Stacks K) :
    (all K).Runs (steps s) s (fun _ => []) := by
  let e := (Fintype.equivFin K).symm
  have h := cleanup_exact (List.ofFn e) (List.nodup_ofFn.mpr e.injective) s
  have hm (i : K) : i ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective i)
  have hb : erased (List.ofFn e) s = fun _ => [] := by funext i; simp [erased, hm]
  have hs := e.sum_comp (fun i => (s i).length)
  simpa only [all, e, steps, List.map_ofFn, List.sum_ofFn, Function.comp_apply, hs,
    List.length_ofFn, hb] using h

/-- An installed cleanup resumes at the caller's designated label in exactly its local time.
Using one label map per saved sign retains that sign through every pop and the return. -/
theorem all_linked [Fintype K] [DecidableEq K] [DecidableEq L] (target : StackCode L R)
    (ports : K → L) (hp : Function.Injective ports) (label : (all K).State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = ((all K).body.code q).rename ports (fun x => x.elim resume label)) :
    StackRuns target (steps (base ∘ ports)) (label (all K).body.entry) base resume
      (installStacks ports base (fun _ => [])) := by
  have h := (all_runs (base ∘ ports)).lift ports hp (fun x => x.elim resume label) base (by
    rintro (_ | q) hr
    · contradiction
    · exact rows q)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end TeamPrivateCleanup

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

/-- A single expression guard checks precisely its truth value. -/
theorem term_checks (a : Term) (e : List ℕ) : Checks a.guard e (fun bank => a.eval e bank) :=
  a.value_guard e

theorem flat_checks {α : Type*} (rows : List α) (emit : α → List Op)
    (test : α → (ℕ → Bool) → Bool)
    (h : ∀ i ∈ rows, ∀ ops (f : Flags) v, value (emit i ++ ops) f v =
      value ops ⟨f.ok && test i (lookup v), f.minus⟩ v) (ops : List Op) (f : Flags) (v : List Bool) :
    value (rows.flatMap emit ++ ops) f v =
      value ops ⟨f.ok && rows.all (fun i => test i (lookup v)), f.minus⟩ v := by
  induction rows generalizing f with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.all_cons]
    rw [h i (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]
    simp [Bool.and_assoc]

/-- Repeating a guard over an interval checks all copies in their original order. -/
theorem loop_checks (b : NatExpr) (s : Stmt) (e : List ℕ) (test : ℕ → (ℕ → Bool) → Bool)
    (h : ∀ i < b.eval e, Checks s (i :: e) (test i)) :
    Checks (.loop b s) e (fun bank => (List.range (b.eval e)).all fun i => test i bank) :=
  fun ops f v => flat_checks (List.range (b.eval e)) (fun i => s.expand (i :: e)) test
    (fun i hi => h i (List.mem_range.mp hi)) ops f v

/-- Concatenating a list of guard fragments conjoins their checks. -/
theorem sequence_checks {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (test : α → (ℕ → Bool) → Bool) (h : ∀ x ∈ xs, Checks (s x) e (test x)) :
    Checks (sequence (xs.map s)) e (fun bank => xs.all fun x => test x bank) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flat_checks xs _ test h ops f v

/-- Acceptance of the emitted zero-pinning instructions is equivalent to the
pointwise condition on all designated addresses. -/
theorem zeroRow_correct (copies lanes : ℕ) (p : Port) (e : List ℕ) :
    Checks (zeroRow copies lanes p) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  apply term_checks

/-- Compiled equality rows test all designated bit equalities and leave every wire intact. -/
theorem equalRow_correct (copies lanes : ℕ) (p q : Port) (e : List ℕ) :
    Checks (equalRow copies lanes p q) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k =>
        decide (bank (p.atBit i k) = bank (q.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  simpa only [Term.eval_equal, Term.eval, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
    List.getD_cons_succ] using term_checks
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))) (k :: i :: e)

/-- The Boolean zero test is the semantic zero-pin record. -/
theorem zero_checks_iff (copies lanes : ℕ) (p : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) =
      true ↔ zeroValid bank copies lanes p := by simp [zeroValid]

/-- The Boolean wire-pairing test is the semantic interval equality. -/
theorem equal_checks_iff (copies lanes : ℕ) (p q : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k =>
      decide (bank (p.atBit i k) = bank (q.atBit i k))) = true ↔ equalValid bank copies lanes p q := by
  simp [equalValid]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGlobalExpansion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {I Sing Param Gadget E : Type*} {n b h K s : ℕ}

abbrev EndpointWords (I : Type*) (n w : ℕ) := I → Ports (fun _ : Ends n => w)

def commonEnds (y : I → Vertex n → Fin (h*b) → Bool) : EndpointWords I n (h*b) :=
  fun i p => y i p.1

variable [Fintype I] [CommRing E]

theorem sum_internal (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → EndpointWords I n (h*b) → Entry Param Gadget)
    (w : Sing → Bool) (x : EndpointWords I n (h*b)) :
    (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
      interpret values (globalEntry pos D host w x u z)) =
      interpret values (host w x) * ∏ i, ∏ e : Vertex n, if x i (e,false) = x i (e,true) then 1 else 0 := by
  let f (i : I) (u : Selector n K h) (z : (packetNetwork D b s u).Assignment) :=
    interpret values (assignmentEntry (packetNetwork D b s u)
      (packetTables (fun p => gadget (Param := Param) (pos i p)) D u) z (x i))
  simp only [globalEntry, map_mul, map_prod]
  change (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
    interpret values (host w x) * ∏ i, f i (u i) (z i)) = _
  simp_rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ u : I → Selector n K h, ∏ i, ∑ z, f i (u i) z :=
      Finset.sum_congr rfl fun u _ => (Fintype.prod_sum (fun i z => f i (u i) z)).symm
    _ = ∏ i, ∑ u, ∑ z, f i u z := (Fintype.prod_sum (fun i u => ∑ z, f i u z)).symm
    _ = _ := Finset.prod_congr rfl fun i _ => packet_sum_tagged (pos i) values (ht i) D (x i)

theorem sum_ends (host : EndpointWords I n (h*b) → MvPolynomial Param E) :
    (∑ x, host x * ∏ i, ∏ e : Vertex n, if x i (e,false) = x i (e,true) then 1 else 0) =
    ∑ y : I → Vertex n → Fin (h*b) → Bool, host (commonEnds y) := by
  symm
  apply Fintype.sum_of_injective commonEnds
  · intro a b hab
    funext i e
    exact congrFun (congrFun hab i) (e, false)
  · intro x hx
    have hd : ¬∀ i e, x i (e,false) = x i (e,true) := by
      intro hh
      apply hx
      refine ⟨fun i e => x i (e,false), ?_⟩
      funext i ⟨e,j⟩
      cases j with
      | false => rfl
      | true => exact hh i e
    push Not at hd
    obtain ⟨i,e,he⟩ := hd
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he]
  · intro y
    simp [commonEnds]

variable [Fintype Sing]

/-- The full sum over all packet selectors, internal cube assignments and
independent endpoint words equals the old sum with a single word per wire. -/
theorem packet_global_expansion (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w, ∑ x, ∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
      interpret values (globalEntry pos D host w x u z)) =
    ∑ w, ∑ y : I → Vertex n → Fin (h*b) → Bool, interpret values (host w (fun i p => y i p.1)) := by
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [sum_internal pos values ht D host w]
  exact sum_ends (fun x => interpret values (host w x))

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueNumberedExpansion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Branch ParseTable
open scoped BigOperators Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]
variable {E : Type*} [Field E]

/-- The numbered contraction used at the geometric branch is precisely the relabeling
of the signed diagonal's substituted polynomial. -/
theorem numberedSubstituted_eq_rename (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    numberedSubstituted E k s e layout pins = rename (numberedLabelEquiv e k s)
      (substituted E k s layout pins) := by
  have hm (μ : DegreeMonomial (Fin (k+1) × Bool) (k+1)) :
      numberedMonomial e μ = degreeEquiv e (k+1) μ :=
    Subtype.ext (degreeEquiv_val e μ).symm
  simp only [numberedSubstituted, substituted, map_sum, map_prod, hm, numberedTable_reindex]

/-- Any assignment expansion of the physical row yields the same assignment
expansion on the numbered variables after mapping every multiplicity vector. -/
theorem numberedSubstituted_expand {Path : Type*} [Fintype Path] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (μ : Path → PairedParameters k s →₀ ℕ) (a : Path → E)
    (hex : substituted E k s layout pins = ∑ i, monomial (μ i) (a i)) :
    numberedSubstituted E k s e layout pins =
      ∑ i, monomial ((μ i).mapDomain (numberedLabelEquiv e k s)) (a i) := by
  rw [numberedSubstituted_eq_rename, hex, map_sum]
  simp only [rename_monomial]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNumberedTallies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial ParseTable
open scoped BigOperators Classical

variable {Team Team' Param Param' Gadget E : Type*} [Fintype Team] [Fintype Team']
    [Fintype Param] [Fintype Param'] [Fintype Gadget] [Field E] {b : ℕ}

namespace Tally

/-- Relabel both arrays without changing any occurrence. The team map is the
physical row-major enumeration and the parameter map is the chosen numbering
of the actual grammar labels. -/
def renumber (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) : Tally Team' Param' Gadget b where
  powers i p j := t.powers (teams.symm i) (params.symm p) j
  counts i g := t.counts (teams.symm i) g

omit [Fintype Gadget] in
/-- Numbering sends the formal exponent through the ordinary domain map. -/
theorem renumber_exponents (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) :
    (t.renumber teams params).exponents = t.exponents.mapDomain params := by
  simp only [exponents, Finsupp.mapDomain_finsetSum, batchExponent, Finsupp.mapDomain_single]
  apply Fintype.sum_equiv teams.symm
  intro i
  apply Fintype.sum_equiv params.symm
  intro p
  simp only [renumber, Equiv.apply_symm_apply]
  rfl

omit [Fintype Param] [Fintype Param'] in
/-- Scalar multiplicities use the identical table-position alphabet. -/
theorem renumber_coefficient (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) (values : Gadget → E) :
    (t.renumber teams params).coefficient values = t.coefficient values := by
  unfold coefficient
  apply Finset.prod_congr rfl
  intro g _
  exact congrArg (fun a : ℕ => values g ^ a) (teams.symm.sum_comp (fun i => t.counts i g))

end Tally

/-- The physical expansion, in the exact team and parameter coordinates
required by the numbered signed branch and the native subtotal reader. -/
theorem numbered_tally_expansion {Pin Wire Proc Path : Type*}
    [Fintype Wire] [Fintype Proc] [Fintype Path] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (teams : Team ≃ Team') (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) (values : Gadget → E)
    (t : Path → Tally Team (PairedParameters k s) Gadget b)
    (h : substituted E k s layout pins = ∑ j, monomial (t j).exponents ((t j).coefficient values)) :
    numberedSubstituted E k s ord layout pins =
      ∑ j, monomial ((t j).renumber teams (numberedLabelEquiv ord k s)).exponents
        (((t j).renumber teams (numberedLabelEquiv ord k s)).coefficient values) := by
  simp only [Tally.renumber_exponents, Tally.renumber_coefficient]
  exact numberedSubstituted_expand k s ord layout pins _ _ h

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseFactorCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

theorem word_offset (ws : List ℕ) (bank : ℕ → Bool) (shift off : ℕ) :
    word bank (ws.map (shift + off + ·)) = word (data shift bank) (ws.map (off + ·)) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.map_cons, word, ih]
    simp [data, Nat.add_assoc]
    rfl

/-- Physical offsets behind the auxiliary scratch region realize the original
unshifted site-box assignment. -/
theorem Factor.observe_shift (f : Factor) (shift off copy : ℕ) (bank : ℕ → Bool) :
    (f.shift shift).observe bank (shift+off) copy = f.observe (data shift bank) off copy := by
  cases f <;> simp only [Factor.shift, observe, word_offset, Port.atBit_shift]; simp [data, Nat.add_assoc]
  rfl

theorem sign_total (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSign off f).eval e bank =
      ((f.observe bank (off.eval e) (copy.eval e)).map Prod.fst).getD false := by
  cases h : f.observe bank (off.eval e) (copy.eval e) with
  | some bg => exact factorSign_correct f off copy e bank bg.1 bg.2 h
  | none =>
    cases f with
    | sign ws rs =>
      apply Bool.eq_false_iff.mpr
      intro ht
      rw [factorSign, rowTest_correct, tableWires_eval] at ht
      simp only [Factor.observe, Option.map_eq_none_iff] at h
      simp [h] at ht
    | _ => rfl

theorem factor_acts (aux : ℕ) (f : Factor) (idx off copy : NatExpr) (e : List ℕ) :
    Acts (factorBody aux f idx off copy) e (fun bank st =>
      updateObservation (f.observe (data aux bank) (off.eval e) (copy.eval e)) st) := by
  intro ops st v
  simp only [factorBody, Stmt.expand, List.append_assoc, Term.value_guard, Term.value_sign]
  have hpass := Bool.eq_iff_iff.mpr (factorPass_correct (f.shift aux) (.add (.lit aux) off) copy e (lookup v))
  rw [hpass, sign_total (f.shift aux) (.add (.lit aux) off) copy e (lookup v)]
  simp only [NatExpr.eval, Factor.observe_shift, updateObservation]

/-- The generator scans all repeated one-copy boxes while preserving their actual
order and signs. No expanded list of per-copy factor records is an input. -/
theorem factor_sweep (D : Directory) (aux : ℕ) (e : List ℕ) :
    Acts (sweep (factorBody aux) D.blocks 0) e (fun bank st =>
      D.occurrences.foldl (fun f o => updateObservation (o.factor.observe (data aux bank) o.offset o.copy) f) st) := by
  intro ops f v
  have h := sweep_acts (factorBody aux) D.blocks 0 e
    (fun bank st z => updateObservation (z.1.factor.observe (data aux bank) z.1.offset z.1.copy) st)
    (factor_acts aux) ops f v
  rw [D.blocks_visits] at h
  rw [h]
  congr 1
  conv_rhs => rw [← List.zipIdx_map_fst 0 D.occurrences]
  simp only [List.foldl_map]

/-- The compiled indicator matches the original occurrence, on both passing and
malformed assignments. -/
theorem factorSelect_total (id aux : ℕ) (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSelect (.add (.lit aux) off) id (f.shift aux)).eval e bank =
      selected id (data aux bank) ⟨f, off.eval e, copy.eval e⟩ := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | gadget wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, rowTest_correct, NatExpr.eval,
      tableWires_eval, word_offset]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | truth wires rows => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp
  | sign wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | unary i p => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp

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

/-- The physical address used by the checker is its slab base plus the
numeric row-major index, with the candidate count varying fastest. -/
theorem flagAddress (base copies terms : ℕ) (t : Fin terms) (i k : Fin (copies+1)) :
    Prefix.address (termBase base copies t) copies i k =
      base + (flagIndex copies terms (t, i, k)).val := by
  change base + t.val * ((copies + 1) * (copies + 1)) + i.val * (copies + 1) + k.val =
    base + (k.val + (copies + 1) * i.val + ((copies + 1) * (copies + 1)) * t.val)
  ring

/-- Each addressed bit in the canonical auxiliary word equals the corresponding flag. -/
theorem canonicalAux_at (bank : ℕ → Bool) (copies terms : ℕ) (s : Port) (w : ℕ)
    (t : Fin terms) (i k : Fin (copies+1)) :
    canonicalAux bank copies terms s w (flagIndex copies terms (t,i,k)) =
      decide (earlier bank s w t i = k) := by
  unfold canonicalAux
  rw [Equiv.symm_apply_apply]

/-- Characterization for a slab at any offset, including a profile row
embedded between other profile or gadget-count rows. -/
theorem accept_iff_aux (dataBank physical : ℕ → Bool) (base copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (x : Fin (auxSize copies hist.length) → Bool)
    (hx : ∀ q, physical (base + q.val) = x q) :
    Accept dataBank copies s w hist routes (bankFlags physical base copies) ↔
      profileValid dataBank copies s w hist routes ∧ x = canonicalAux dataBank copies hist.length s w := by
  have hg (t : Fin hist.length) (i k : Fin (copies+1)) :
      bankFlags physical base copies t i k = x (flagIndex copies hist.length (t,i,k)) := by
    rw [bankFlags, flagAddress base copies hist.length t i k, hx]
  rw [accept_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨t,i,k⟩, rfl⟩ := (flagIndex copies hist.length).surjective q
    rw [canonicalAux_at, ← hg]
    exact h t t.isLt i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl t ht i hi k hk
    let t' : Fin hist.length := ⟨t, ht⟩
    let i' : Fin (copies+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (copies+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg t' i' k').trans (canonicalAux_at ..)

/-- The checker sees the untouched original assignment after the prepended
slab and reads the guessed vector at its row-major addresses. -/
theorem accept_stack_iff (copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (v : List Bool) (x : Fin (auxSize copies hist.length) → Bool) :
    Accept (data (auxSize copies hist.length) (lookup (List.ofFn x ++ v))) copies s w hist routes
        (bankFlags (lookup (List.ofFn x ++ v)) 0 copies) ↔
      profileValid (lookup v) copies s w hist routes ∧ x = canonicalAux (lookup v) copies hist.length s w := by
  have hd : data (auxSize copies hist.length) (lookup (List.ofFn x ++ v)) = lookup v :=
    funext (lookup_after_prefix x v)
  rw [hd]
  apply accept_iff_aux
  intro q
  rw [Nat.zero_add, lookup_prefix]

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalCommon
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 512
set_option maxRecDepth 3000

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Param Gadget E : Type*} [CommSemiring E]

theorem split_sum {A U V R : Type*} [Fintype A] [Fintype U] [Fintype V] [AddCommMonoid R]
    (e : A ≃ U × V) (f : U → V → R) (g : A → R) (he : ∀ x y, f x y = g (e.symm (x,y))) :
    ∑ x, ∑ y, f x y = ∑ a, g a :=
  (Fintype.sum_prod_type (fun v : U × V => f v.1 v.2)).symm.trans
    (Fintype.sum_equiv e.symm _ g fun v => he v.1 v.2)

theorem same_sum {A R : Type*} [AddCommMonoid R] (i j : Fintype A) (f : A → R) :
    ∑ x ∈ @Finset.univ A i, f x = ∑ x ∈ @Finset.univ A j, f x :=
  congrArg (fun t : Fintype A => ∑ x ∈ @Finset.univ A t, f x) (Subsingleton.elim i j)

theorem pinned_explicit {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (bi : Fintype (B → Bool)) (ai : Fintype (A → Bool)) (e : A ↪ B) (w : (A → Bool) → R) :
    (∑ x ∈ @Finset.univ (B → Bool) bi, if ∀ j ∉ Set.range e, x j = false then w (x ∘ e) else 0) =
      ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  exact (same_sum bi _ _).trans ((sum_pinned e w).trans (same_sum _ ai w))

theorem split_pinned {A B U V R : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [AddCommMonoid R] (ai : Fintype (A → Bool)) (e : (B → Bool) ≃ U × V) (slot : A ↪ B)
    (f : U → V → R) (w : (A → Bool) → R)
    (hp : ∀ u v, (∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = w (e.symm (u,v) ∘ slot))
    (hn : ∀ u v, (¬∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = 0) :
    (∑ u, ∑ v, f u v) = ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  let g (x : B → Bool) := if ∀ i ∉ Set.range slot, x i = false then w (x ∘ slot) else 0
  have hg (u v) : f u v = g (e.symm (u,v)) := by
    unfold g
    split
    · exact hp _ _ ‹_›
    · exact hn _ _ ‹_›
  exact (split_sum e f g hg).trans (pinned_explicit inferInstance ai slot w)

/-- Fix the private assignments. The two equal end words of each antipodal
pair and the retained singleton wires are exactly the original exterior bits
after deleting the zero-filled tails. -/
theorem sum_host_common (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) :
    (∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    ∑ y : LiveBit N cell → Bool, interpret values (assignmentEntry N tags
      ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x) := by
  let w (y : LiveBit N cell → Bool) := interpret values (assignmentEntry N tags
    ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x)
  let f (single : SingleSlot n d blocks width → Bool) (pairs : Packet n d blocks → Vertex n → Fin width → Bool) :=
    interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))
  apply split_pinned inferInstance (commonEquiv n d blocks width) slot f w
  · intro single pairs hp
    unfold f
    rw [host_common, ite_eq_left hp]
    rfl
  · intro single pairs hn
    unfold f
    rw [host_common, ite_eq_right hn, map_zero]

/-- Sum all shared crossing bits and all private cell assignments, counting
each full assignment once and reading the original exterior port values. -/
theorem sum_common_eq_value (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits) :
    (∑ privateBits, ∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    N.value (fun v r p => interpret values (tags v r p)) x := by
  simp_rw [sum_host_common N cell slot tags values x]
  rw [value_eq_tag_sum, Finset.sum_comm]
  let outer : (LiveBit N cell → Bool) ≃ N.CrossingAssignment cell :=
    Equiv.piCurry (fun e : N.CrossingEdge cell => fun _ : Fin (N.width e.val) => Bool)
  let e := (outer.prodCongr (Equiv.refl (∀ c, N.InsideAssignment cell c))).trans
    (N.cellAssignmentEquiv cell).symm
  let f (v : (LiveBit N cell → Bool) × (∀ c, N.InsideAssignment cell c)) :=
    interpret values (assignmentEntry N tags (e v) x)
  exact (Fintype.sum_prod_type f).symm.trans (Fintype.sum_equiv e _ _ fun _ => rfl)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCellTraceNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open VPVNP.RAMTape TeamPrivateTape CellMacro.StackTape

variable {K Q : Type} {m : ℕ} [DecidableEq K] {F : Type*}

/-- Lift a stack terminal output to the native finite-state machine. Successful
terminal instructions occur only in a ready state. -/
def terminalOutput (weight : Q → F) : FieldSelect.Return (Control Q m) (Option Bool) F m
  | .ready q, _, _ => weight q
  | .idle q, _, _ | .write _ _ q, _, _ => weight q

/-- At twice the stack clock, each individual consumed choice tape gives exactly
the indicated field output in the installed multitape instruction table. -/
theorem nativeReturn_iff (e : K ≃ Fin m) (C : StackCode K Q) (neg : Q → Bool) (weight : Q → F)
    (fuel : ℕ) (q : Q) (t : Fin m → SymbolTape (Option Bool)) (bs : List Bool) (z : F) :
    FieldSelect.nativeReturn (table e C neg) none (terminalOutput weight) (2*fuel) (.ready q) t bs = some z ↔
      (bs,z) ∈ FieldReplay.leaves C weight fuel q (values e t) := by
  classical
  have idle (q : Control Q m) (t : Fin m → SymbolTape (Option Bool)) :
      (⟨q,fun i => (t i).head,fun _ => none⟩ : TapeCommand _ _ m).apply none t = t := OAI.Computability.BorderVNP.CellMacro.StackTape.stay_eq t q
  induction fuel generalizing q t bs with
  | zero => simp [FieldSelect.nativeReturn,FieldReplay.leaves]
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : C q with
    | halt ok =>
      cases ok <;> cases bs <;> simp [FieldSelect.nativeReturn,FieldReplay.leaves,table,h,terminalOutput,eq_comm]
    | goto r =>
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves,OAI.Computability.BorderVNP.CellMacro.StackTape.stay]
      exact ih r t bs
    | choose l r =>
      rw [FieldReplay.mem_choose_iff C weight fuel q _ l r h]
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,table,h]
      | cons b bs =>
        cases b
        · simpa [FieldSelect.nativeReturn,table,h,OAI.Computability.BorderVNP.CellMacro.StackTape.stay,idle] using ih l t bs
        · simpa [FieldSelect.nativeReturn,table,h,OAI.Computability.BorderVNP.CellMacro.StackTape.stay,idle] using ih r t bs
    | pop k f =>
      let u := (OAI.Computability.BorderVNP.CellMacro.StackTape.pop f (e k) (OAI.Computability.BorderVNP.CellMacro.StackTape.head t)).apply none t
      have hp := ih (f (OAI.Computability.BorderVNP.CellMacro.StackTape.head t (e k))) u bs
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves]
      rw [← OAI.Computability.BorderVNP.CellMacro.StackTape.pop_eq e k f t,OAI.Computability.BorderVNP.CellMacro.StackTape.head_eq]
      exact hp
    | push k b r =>
      let u := (OAI.Computability.BorderVNP.CellMacro.StackTape.seek r (e k) b (OAI.Computability.BorderVNP.CellMacro.StackTape.head t)).apply none t
      have hp := ih r ((OAI.Computability.BorderVNP.CellMacro.StackTape.write r (e k) b (OAI.Computability.BorderVNP.CellMacro.StackTape.head u)).apply none u) bs
      simp only [FieldSelect.nativeReturn,table,h,FieldReplay.leaves]
      rw [← OAI.Computability.BorderVNP.CellMacro.StackTape.push_eq e k b r t]
      exact hp

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFixedCube
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cube Cube.Physical VPVNP MvPolynomial

/-- Scalar extension to the field containing the fixed shortening preserves the
same tuple of actual cube matrices. -/
theorem FixedCube.extend_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F) :
    ValidTables (f ∘ cube.table) := by
  apply cube.valid.specialize
  intro z hz
  have h := congrArg f hz
  rw [map_zero] at h
  have hf : f.comp (Int.castRingHom K) = Int.castRingHom F := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hf, Function.comp_def] using h

/-- In the finite branch field both the fixed shortening and every actual cube
entry have the jointly specialized values, independently of the later layout. -/
theorem FixedCube.chart_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F)
    {D m q k s : ℕ} {G : Crossing.PaidIdentity F D m}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G (f ∘ cube.table) q k s ord} (chart : AdvisedBranch R) :
    ValidTables (fun i => algebraMap R.E₀ chart.E (R.entry (Sum.inr i))) :=
  chart.cube_tables (cube.extend_valid f)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyScatterLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK)

variable {w : ℕ}

theorem recordsAt_congr (m m' : Memory w) (rs : List (ℕ × ℕ)) (p : ℕ)
    (h : RecordsAt m p rs) (he : ∀ a, p ≤ a → a < p+2*rs.length → m' a = m a) :
    RecordsAt m' p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨a,b,ht⟩ := h
    have hp := he p le_rfl (by simp)
    have hp' := he (p+1) (by omega) (by simp; omega)
    refine ⟨hp ▸ a, hp' ▸ b, ih (p+2) ht (fun j hj hbound => he j (by omega) ?_)⟩
    simp only [List.length_cons] at *
    omega

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

theorem bits_congr (m m' : Memory w) (p : ℕ) (bs : List Bool) (hb : BitsAt m p bs)
    (he : ∀ j, p ≤ j → j < p+bs.length → m' j = m j) : BitsAt m' p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    have h := he p le_rfl (by simp)
    refine ⟨h ▸ hb.1, ih _ hb.2 (fun j hj hn => he j (by omega) ?_)⟩
    simp at *; omega

/-- The encoded words can be read from any memory agreeing throughout the raw bit interval. -/
theorem words_congr (m m' : Memory w) (p width : ℕ) (xs : List (List Bool))
    (hx : WordsAt m p xs) (hw : ∀ b ∈ xs, b.length = width)
    (he : ∀ j, p ≤ j → j < p+xs.length*width → m' j = m j) : WordsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    have h := hw b List.mem_cons_self
    have he' : ∀ j, p ≤ j → j < p+width+xs.length*width → m' j = m j := by
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    refine ⟨bits_congr _ _ _ _ hx.1 (fun j hj hh => he' j hj (by omega)),
      ih (p+b.length) hx.2 (fun l hl => hw _ (.tail _ hl)) ?_⟩
    intro j hj hn; exact he' j (by omega) (by omega)

/-- A complete word consumes three setup instructions, eight instructions per
bit including its loop test, a terminal bit-loop test, and three write instructions. -/
theorem wordBody_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p d i : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hw : (s 52).val = bs.length) (hone : (s 63).val = 1)
    (hfit : p+bs.length < 2^w) (hdfit : d+1 < 2^w) (hifit : i+1 < 2^w)
    (hb : BitsAt m p bs) :
    ∃ es t, Runs pub mac wordBody s m es t (Function.update m d (word w (value bs))) ∧
      TraceOK es [] (8*bs.length+7) ∧ Preserves scratch s t ∧
      (t 50).val = p+bs.length ∧ (t 53).val = d+1 ∧ (t 54).val = i+1 := by
  let a := effect false s m startWord
  have ha := effect_runs pub mac false s m startWord (by decide)
  change Runs pub mac startWord s m a.trace a.bank m at ha
  have a50 : (a.bank 50).val = p := by simpa [a,startWord,effect,Code.block,Function.update] using hp
  have a55 : (a.bank 55).val = 0 := by simp [a,startWord,effect,Code.block,Function.update]
  have a52 : (a.bank 52).val = 0+bs.length := by simpa [a,startWord,effect,Code.block,Function.update] using hw
  have a63 : (a.bank 63).val = 1 := by simpa [a,startWord,effect,Code.block,Function.update] using hone
  obtain ⟨fs,y,loop,ht,hy,hy50,hy56⟩ := bitLoop_runs pub mac a.bank m bs a50 a55 a52 a63 rfl hfit hb
  have h1 : s 63 = 1 := Fin.ext (by rw [hone, ← DiagonalResidueRAM.word_one]; exact
    (word_val w 1 (hone ▸ (s 63).isLt)).symm)
  have hyacc : y 56 = word w (value bs) := by
    simpa [a,startWord,Code.block,effect,Function.update,h1] using hy56
  have y53 : (y 53).val = d := by
    rw [hy 53 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hd
  have y54 : (y 54).val = i := by
    rw [hy 54 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hi
  have y63 : (y 63).val = 1 := (congrArg Fin.val (hy 63 (by decide))).trans a63
  let e := effect false y m finishWord
  have run := effect_runs pub mac false y m finishWord (by decide)
  change Runs pub mac finishWord y m e.trace e.bank e.mem at run
  have hem : e.mem = Function.update m d (word w (value bs)) := by
    simp [e,finishWord,Code.block,effect,y53,hyacc]
  rw [hem] at run
  refine ⟨_,e.bank,.seq ha (.seq loop run),?_,?_,?_,?_,?_⟩
  · have hta : TraceOK a.trace [] 3 := by simp [a,startWord,Code.block,effect,TraceOK,tick]
    have hte : TraceOK e.trace [] 3 := by simp [e,finishWord,Code.block,effect,TraceOK,tick]
    have he : 3 + (8*bs.length+1+3) = 8*bs.length+7 := by omega
    simpa only [List.nil_append, he] using hta.append (ht.append hte)
  · intro j hj
    have hd' : j ∉ digitScratch := fun h => hj (by simpa [scratch,digitScratch] using
      (show j = 50 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 59 ∨ j = 60 ∨ j = 61 from by
        simp [digitScratch] at h; tauto))
    have h₁ := hy j hd'
    simp [scratch] at hj
    simpa [e,finishWord,Code.block,effect,a,startWord,Function.update,hj] using h₁
  · simpa [e,finishWord,Code.block,effect,Function.update] using hy50
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 53).val+(y 63).val < 2^w by omega),y53,y63]
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 54).val+(y 63).val < 2^w by omega),y54,y63]

/-- All words are packed in sequence, on disjoint bounded input and output intervals.
The destination stores coincide with the mathematical little-endian interpretation. -/
theorem wordsLoop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (xs : List (List Bool)) {p d i width total : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hc : (s 51).val = total) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : i+xs.length = total) (hwidth : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac (.whileLt 54 51 wordBody) s m es t (outputMemory m d xs) ∧
      TraceOK es [] (xs.length*(8*width+8)+1) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  induction xs generalizing s m p d i with
  | nil =>
    have heq : s 54 = s 51 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,by simpa using hd⟩
    simp [TraceOK,tick]
  | cons b xs ih =>
    obtain ⟨hbits,hrest⟩ := hb
    have hbwidth := hwidth b List.mem_cons_self
    have hn := fun l (h : l ∈ xs) => hwidth l (.tail b h)
    simp only [List.length_cons, Nat.succ_mul] at hlen hfit hdfit hsep
    have htotal : total < 2^w := hc ▸ (s 51).isLt
    have guard : s 54 < s 51 := by change (s 54).val < (s 51).val; omega
    obtain ⟨es,t,run,htrace,hp',ht50,ht53,ht54⟩ := wordBody_runs pub mac s m b hp hd hi
      (hw.trans hbwidth.symm) hone (by omega) (by omega) (by omega) hbits
    let m' := Function.update m d (word w (value b))
    have hr : WordsAt m' (p+b.length) xs :=
      words_congr m m' _ width xs hrest hn (fun j hj hj' => by
        have : j ≠ d := by omega
        simp [m',this])
    obtain ⟨fs,z,loop,hft,hpr,hz50,hz53⟩ := ih t m' ht50 ht53 ht54
      ((congrArg Fin.val (hp' 51 (by decide))).trans hc) ((congrArg Fin.val (hp' 52 (by decide))).trans hw)
      ((congrArg Fin.val (hp' 63 (by decide))).trans hone) (by omega) hn (by omega) (by omega)
      (by omega) hr
    refine ⟨_,z,.whileStep guard run loop,?_,hp'.trans hpr,by simp only [List.length_cons, Nat.succ_mul]; omega,by simp only [List.length_cons]; omega⟩
    have he : 8*b.length+7+(xs.length*(8*width+8)+1)+1 = (b::xs).length*(8*width+8)+1 := by rw [List.length_cons,Nat.succ_mul xs.length (8*width+8)]; omega
    simpa only [he, List.nil_append] using (htrace.append hft).cons_tick

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {s : Bank w} {m : Memory w} {f : Frame} {i : ℕ}

theorem ready_update {d : Reg} (hd : 6 < d.val) (v : Word w) (h : f.Ready i s) :
    f.Ready i (Function.update s d v) := by
  have ne (j : Reg) (hj : j.val ≤ 6) : j ≠ d := by rintro rfl; omega
  simpa only [Frame.Ready, Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)), Function.update_of_ne (ne 2 (by decide)),
    Function.update_of_ne (ne 3 (by decide)), Function.update_of_ne (ne 4 (by decide)),
    Function.update_of_ne (ne 5 (by decide)), Function.update_of_ne (ne 6 (by decide))] using h

def frameBank (s : Bank w) (m : Memory w) (pub : Arg → Word w) (d : Reg)
    (field : Word 8) : Bank w :=
  let u := Function.update (Function.update s 62 (pub 0)) 63 (Fin.ofNat _ field.val)
  Function.update (Function.update u 62 (BinaryOp.add.eval (u 62) (u 63))) d
    (m ((pub 0).val + field.val))

theorem frame_run (d : Reg) (field : Word 8) (fit : (pub 0).val + field.val < 2^w) :
    Runs pub macros (readFrame d 62 63 field) s m
      [tick w, tick w, tick w, loadEvent m ((pub 0).val + field.val)] (frameBank s m pub d field) m := by
  let u := Function.update s 62 (pub 0)
  let v := Function.update u 63 (Fin.ofNat _ field.val : Word w)
  let z := Function.update v 62 (BinaryOp.add.eval (v 62) (v 63))
  have a : Runs pub macros (.publicWord 62 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 63 field) u m [tick w] v m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.binary .add 62 62 63) v m [tick w] z m := Runs.localStep m rfl rfl
  have addr : (z 62).val = (pub 0).val + field.val := by
    simp only [z, v, u, Function.update_self, Function.update_of_ne (by decide : (62 : Reg) ≠ 63),
      BinaryOp.eval, Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : field.val < 2^w),
      Nat.mod_eq_of_lt fit]
  have h := Runs.load pub macros d 62 z m
  rw [addr] at h
  exact a.seq (b.seq (c.seq h))

/-- Reading the three physical frame words initializes the entire live register invariant. -/
theorem setup_run (fit : (pub 0).val + 15 < 2^w) :
    ∃ t, Runs pub macros setup s m (setupTrace pub m) t m ∧ (Frame.ofMemory pub m).Ready 0 t := by
  let u₀ := Function.update s 0 (0 : Word w)
  let u₁ := Function.update u₀ 1 (1 : Word w)
  let u₂ := Function.update u₁ 2 (3 : Word w)
  let u₃ := frameBank u₂ m pub 3 0
  let u₄ := frameBank u₃ m pub 4 14
  let u₅ := frameBank u₄ m pub 5 15
  let u₆ := Function.update u₅ 6 (u₅ 0)
  have a : Runs pub macros (.constant 0 0) s m [tick w] u₀ m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 1 1) u₀ m [tick w] u₁ m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.constant 2 3) u₁ m [tick w] u₂ m := Runs.localStep m rfl rfl
  have d := frame_run (s := u₂) (m := m) (macros := macros) 3 0
    (show (pub 0).val + (0 : Word 8).val < 2^w from by change (pub 0).val + 0 < 2^w; omega)
  have e := frame_run (s := u₃) (m := m) (macros := macros) 4 14
    (show (pub 0).val + (14 : Word 8).val < 2^w from by change (pub 0).val + 14 < 2^w; omega)
  have f := frame_run (s := u₄) (m := m) (macros := macros) 5 15 fit
  have g : Runs pub macros (.copy 6 0) u₅ m [tick w] u₆ m := Runs.localStep m rfl rfl
  refine ⟨u₆, a.seq (b.seq (c.seq (d.seq (e.seq (f.seq g))))), ?_⟩
  simp (config := { decide := true }) [Frame.Ready, Frame.ofMemory, u₆, u₅, u₄, u₃, u₂, u₁,
    u₀, frameBank, Nat.mod_eq_of_lt (by omega : 3 < 2^w),
    Nat.mod_eq_of_lt (by omega : 1 < 2^w)]

/-- Multiplication and addition compute the true owner address before the physical load. -/
theorem owner_run (ready : f.Ready i s) (fit : f.address i + 2 < 2 ^ w) :
    ∃ t, Runs pub macros readOwner s m [tick w, tick w, loadEvent m (f.address i)] t m ∧
      f.Ready i t ∧ (t 7).val = f.address i ∧ t 8 = m (f.address i) := by
  let r₁ := Function.update s 7 (BinaryOp.mul.eval (s 6) (s 2))
  let r₂ := Function.update r₁ 7 (BinaryOp.add.eval (r₁ 7) (r₁ 4))
  have a : Runs pub macros (.binary .mul 7 6 2) s m [tick w] r₁ m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.binary .add 7 7 4) r₁ m [tick w] r₂ m := Runs.localStep m rfl rfl
  have hx := ready.2.2.2.2.2.2
  have hy := ready.2.2.1
  have hb := ready.2.2.2.2.1
  have hmul : i * 3 < 2 ^ w := by unfold Frame.address at fit; omega
  have haddr : (r₂ 7).val = f.address i := by
    simp (config := { decide := true }) only [r₂, r₁, BinaryOp.eval, Function.update_self,
      Function.update_of_ne (by decide : (4 : Reg) ≠ 7), Fin.val_add, Fin.val_mul,
      hx, hy, hb, Nat.mod_eq_of_lt hmul]
    exact Nat.mod_eq_of_lt (show f.address i < 2^w by omega)
  have c := Runs.load pub macros 8 7 r₂ m
  rw [haddr] at c
  refine ⟨_, a.seq (b.seq c), ready_update (by decide) _ (ready_update (by decide) _
    (ready_update (by decide) _ ready)), ?_, Function.update_self ..⟩
  simpa (config := { decide := true }) using haddr

/-- The two loads fetch the actual pointer and length in the adjacent columns. -/
theorem args_run (ready : f.Ready i s) (addr : (s 7).val = f.address i)
    (fit : f.address i + 2 < 2 ^ w) :
    ∃ t, Runs pub macros readArgs s m
        [tick w, loadEvent m (f.address i + 1), tick w, loadEvent m (f.address i + 2)] t m ∧
      f.Ready i t ∧ t 9 = m (f.address i + 1) ∧ t 10 = m (f.address i + 2) := by
  let r₁ := Function.update s 7 (BinaryOp.add.eval (s 7) (s 1))
  have h₁ : (r₁ 7).val = f.address i + 1 := by
    simp only [r₁, Function.update_self, BinaryOp.eval, Fin.val_add, addr, ready.2.1,
      Nat.mod_eq_of_lt (by omega : f.address i + 1 < 2^w)]
  let r₂ := Function.update r₁ 9 (m (f.address i + 1))
  let r₃ := Function.update r₂ 7 (BinaryOp.add.eval (r₂ 7) (r₂ 1))
  have hone : (r₁ 1).val = 1 := by simpa (config := { decide := true }) [r₁] using ready.2.1
  have h₃ : (r₃ 7).val = f.address i + 2 := by
    simp (config := { decide := true }) only [r₃, r₂, Function.update_self, BinaryOp.eval, Fin.val_add,
      Function.update_of_ne (by decide : (7 : Reg) ≠ 9), Function.update_of_ne (by decide : (1 : Reg) ≠ 9),
      h₁, hone]
    exact Nat.mod_eq_of_lt fit
  have a : Runs pub macros (.binary .add 7 7 1) s m [tick w] r₁ m := Runs.localStep m rfl rfl
  have b := Runs.load pub macros 9 7 r₁ m
  rw [h₁] at b
  have c : Runs pub macros (.binary .add 7 7 1) r₂ m [tick w] r₃ m := Runs.localStep m rfl rfl
  have d := Runs.load pub macros 10 7 r₃ m
  rw [h₃] at d
  refine ⟨_, a.seq (b.seq (c.seq d)), ready_update (by decide) _
    (ready_update (by decide) _ (ready_update (by decide) _ (ready_update (by decide) _ ready))),
    ?_, Function.update_self ..⟩
  simp (config := { decide := true }) [r₃, r₂]

/-- Incrementing the directory index on a live row does not wrap the machine word. -/
theorem increment_run (ready : f.Ready i s) (lt : i < f.count) :
    ∃ t, Runs pub macros increment s m [tick w] t m ∧ f.Ready (i + 1) t := by
  let t := Function.update s 6 (BinaryOp.add.eval (s 6) (s 1))
  refine ⟨t, Runs.localStep m rfl rfl, ?_⟩
  have fit : i + 1 < 2 ^ w := by
    have h := (s 5).isLt
    rw [ready.2.2.2.2.2.1] at h
    omega
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ready
  simp (config := { decide := true }) [Frame.Ready, t, BinaryOp.eval, h₀, h₁, h₂, h₃, h₄,
    h₅, Fin.val_add, h₆, Nat.mod_eq_of_lt fit]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

theorem owner_guard {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (owner : s 8 = m (f.address i)) :
    s 3 = s 8 ↔ (m (f.address i)).val = f.team := by
  rw [owner]
  exact ⟨fun e => (congrArg Fin.val e.symm).trans ready.2.2.2.1,
    fun e => Fin.ext (ready.2.2.2.1.trans e.symm)⟩

/-- Each admitted private path at this directory row realizes exactly the indicated
signed burst. A skipped row has a unique ordinary bookkeeping history. -/
theorem row_run {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (fit : f.address i + 2 < 2^w) (more : i < f.count)
    {result : Option Outcome} (valid : f.Valid m macros i result) :
    ∃ es t, Runs pub macros body s m es t m ∧ f.Ready (i+1) t ∧
      tick w :: es = f.rowTrace m i result := by
  obtain ⟨u,ru,hu,ptr,owner⟩ := owner_run (pub := pub) (macros := macros) (m := m) ready fit
  by_cases own : (m (f.address i)).val = f.team
  · rw [Frame.Valid, ite_eq_left own] at valid
    obtain ⟨o,rfl,span,path⟩ := valid
    obtain ⟨v,rv,hv,base,len⟩ := args_run (pub := pub) (macros := macros) (m := m) hu ptr fit
    have call : Runs pub macros (.call 0 9 10) v m [f.callEvent m i o] v m := by
      apply private_iff.mpr
      rw [base, len]
      exact ⟨span,rfl,rfl,o,path,rfl⟩
    have br := Runs.ifEq (s := u) (m := m) (pub := pub) (macros := macros) (x := 3) (y := 8) (a := .seq readArgs (.call 0 9 10)) (b := .nop)
      (by simpa only [(owner_guard hu owner).2 own, ite_true] using rv.seq call)
    obtain ⟨z,rz,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hv more
    exact ⟨_,z,ru.seq (br.seq rz),hz,rfl⟩
  · have hn : u 3 ≠ u 8 := mt (owner_guard hu owner).1 own
    have : result = none := by simpa only [Frame.Valid, own, ite_false] using valid
    subst result
    have nop : Runs pub macros .nop u m [tick w] u m := Runs.localStep m rfl rfl
    have br := Runs.ifEq (s := u) (m := m) (pub := pub) (macros := macros) (x := 3) (y := 8) (a := .seq readArgs (.call 0 9 10)) (b := .nop)
      (by simpa only [hn, ite_false] using nop)
    obtain ⟨z,rz,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hu more
    exact ⟨_,z,ru.seq (br.seq rz),hz,rfl⟩

/-- Conversely, every normal return at this row is the history of an admitted private
outcome on the owner's actual interval, or the skip history of a different team. -/
theorem row_decode {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (ready : f.Ready i s) (fit : f.address i + 2 < 2^w) (more : i < f.count)
    {es t mt} (run : Runs pub macros body s m es t mt) :
    ∃ result, f.Valid m macros i result ∧ f.Ready (i+1) t ∧ mt = m ∧
      tick w :: es = f.rowTrace m i result := by
  obtain ⟨_,_,_,_,rfl,ownerActual,rest⟩ := seq_split run
  obtain ⟨u,ownerRun,hu,ptr,owner⟩ := owner_run (pub := pub) (macros := macros) (m := m) ready fit
  obtain ⟨rfl,rfl,rfl⟩ := ownerRun.unique_of_deterministic (by decide) ownerActual
  obtain ⟨_,after,afterMem,_,rfl,test,inc⟩ := seq_split rest
  obtain ⟨_,rfl,branch⟩ := eq_split test
  by_cases own : (m (f.address i)).val = f.team
  · simp only [(owner_guard hu owner).2 own, ite_true] at branch
    obtain ⟨_,_,_,_,rfl,argsActual,called⟩ := seq_split branch
    obtain ⟨v,argsRun,hv,base,len⟩ := args_run (pub := pub) (macros := macros) (m := m) hu ptr fit
    obtain ⟨rfl,rfl,rfl⟩ := argsRun.unique_of_deterministic (by decide) argsActual
    obtain ⟨span, hAfter, hMem, o,path,rfl⟩ := private_iff.mp called
    subst after afterMem
    obtain ⟨z,incRun,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hv more
    obtain ⟨rfl,rfl,rfl⟩ := incRun.unique_of_deterministic (by decide) inc
    refine ⟨some o,?_,hz,rfl,?_⟩
    · rw [Frame.Valid, ite_eq_left own]
      exact ⟨o,rfl,by simpa only [base,len] using span,by simpa only [Frame.burst,base,len] using path⟩
    · simp only [base,len]; rfl
  · have hn : u 3 ≠ u 8 := fun h => own ((owner_guard hu owner).1 h)
    simp only [hn, ite_false] at branch
    have nop : Runs pub macros .nop u m [tick w] u m := Runs.localStep m rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := nop.unique_of_deterministic (by decide) branch
    obtain ⟨z,incRun,hz⟩ := increment_run (pub := pub) (macros := macros) (m := m) hu more
    obtain ⟨rfl,rfl,rfl⟩ := incRun.unique_of_deterministic (by decide) inc
    exact ⟨none,by simp [Frame.Valid,own],hz,rfl,rfl⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallTrace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Exact cost of one iteration. The owner pays for two address additions, two
directory reads and the native burst call in place of the other teams' no-op. -/
def Frame.rowCost (f : Frame) (m : Memory w) (i : ℕ) : Option Outcome → ℕ
  | none => 7
  | some _ => 11 + (m (f.address i + 2)).val

/-- Sum of the row charges, including the final failed loop test. -/
def Frame.scanCost (f : Frame) (m : Memory w) : ℕ → List (Option Outcome) → ℕ
  | _, [] => 1
  | i, x :: xs => f.rowCost m i x + f.scanCost m (i+1) xs

theorem trace_append (xs ys : List (TeamRAM.Event w)) :
    traceCost (xs++ys) = traceCost xs + traceCost ys := VPVNP.RAMBuckets.cost_append ..

/-- The native chronological trace incurs the sum of the actual burst and ordinary costs. -/
theorem Frame.traceCost_scan (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    traceCost (f.scanTrace m i xs) = f.scanCost m i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [scanTrace, scanCost, trace_append, ih]
    congr 1
    cases x <;> simp [rowTrace,rowCost,callEvent,burst,traceCost,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra,tick,loadEvent]
    omega

/-- Exactly sixteen ordinary instructions initialize the scan. -/
theorem traceCost_setup (pub : Arg → Word w) (m : Memory w) : traceCost (setupTrace pub m) = 16 := by
  simp [traceCost, setupTrace, VPVNP.RAMBuckets.cost, TeamTranscript.Action.extra,tick,loadEvent]

/-- Setup followed by the full directory costs sixteen fixed ticks plus the charged scan. -/
theorem Frame.traceCost_directory (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    traceCost (setupTrace pub m ++ f.scanTrace m 0 xs) = 16 + f.scanCost m 0 xs := by
  rw [trace_append, traceCost_setup, f.traceCost_scan]

/-- Every admitted array of private choices gives a distinct chronological trace.
The ownership comparison fixes the skip/call status at every row. -/
theorem Frame.scanTrace_inj (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    {i : ℕ} {xs ys : List (Option Outcome)}
    (hx : f.Admitted m macros i xs) (hy : f.Admitted m macros i ys)
    (len : xs.length = ys.length) (eq : f.scanTrace m i xs = f.scanTrace m i ys) : xs = ys := by
  induction xs generalizing i ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨hx,tx⟩ := hx
      obtain ⟨hy,ty⟩ := hy
      have tailLen : xs.length = ys.length := by simpa using len
      by_cases own : (m (f.address i)).val = f.team
      · rw [Valid, ite_eq_left own] at hx hy
        obtain ⟨u,rfl,_⟩ := hx
        obtain ⟨v,rfl,_⟩ := hy
        simp only [scanTrace, rowTrace, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at eq
        have h₁ := congrArg TeamRAM.Event.choices eq.1
        have h₂ := congrArg TeamRAM.Event.sign eq.1
        have uv : u = v := Prod.ext h₁ h₂
        exact congrArg₂ List.cons (congrArg some uv) (ih tx ty tailLen eq.2)
      · rw [Valid, ite_eq_right own] at hx hy
        subst x y
        apply congrArg (List.cons none)
        apply ih tx ty tailLen
        exact List.append_cancel_left eq

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallAccounting
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

theorem scan_charge (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    (i : ℕ) (xs : List (Option Outcome)) (ad : f.Admitted m macros i xs) :
    f.scanCost m i xs = 1 + 7 * xs.length + 4 * (f.ownedRows m i xs.length).length +
      ((f.ownedRows m i xs.length).map (fun j => (m (f.address j + 2)).val)).sum := by
  induction xs generalizing i with
  | nil => simp [Frame.scanCost, Frame.ownedRows]
  | cons x xs ih =>
    obtain ⟨valid, rest⟩ := ad
    rw [Frame.scanCost, ih (i+1) rest]
    by_cases own : (m (f.address i)).val = f.team
    · rw [Frame.Valid, ite_eq_left own] at valid
      obtain ⟨o, rfl, _⟩ := valid
      simp [Frame.rowCost, Frame.ownedRows, List.range'_succ, own]
      omega
    · rw [Frame.Valid, ite_eq_right own] at valid
      subst x
      simp [Frame.rowCost, Frame.ownedRows, List.range'_succ, own]
      omega

/-- All rows cost seven ordinary ticks, with four extra ticks and the argument length
charged at each actual owned row. The setup and the final false guard cost seventeen. -/
theorem Frame.directory_charge (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (macros : TeamOpcode.Macros w 8) (xs : List (Option Outcome)) (ad : f.Admitted m macros 0 xs) :
    traceCost (setupTrace pub m ++ f.scanTrace m 0 xs) =
      17 + 7 * xs.length + 4 * (f.ownedRows m 0 xs.length).length +
        ((f.ownedRows m 0 xs.length).map (fun j => (m (f.address j + 2)).val)).sum := by
  rw [f.traceCost_directory, scan_charge f m macros 0 xs ad]
  omega

theorem scan_weight (f : Frame) (m : Memory w) (i : ℕ) (xs : List (Option Outcome)) :
    ((f.scanTrace m i xs).map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Frame.scanTrace, List.map_append, List.prod_append, ih]
    cases x <;> simp [Frame.rowTrace, tick, loadEvent, Frame.callEvent, TeamRAM.Sign.value]

/-- The entire native history has the product of the private path signs, with multiplicities. -/
theorem Frame.directory_weight (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (xs : List (Option Outcome)) :
    ((setupTrace pub m ++ f.scanTrace m 0 xs).map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod := by
  rw [List.map_append, List.prod_append, scan_weight]
  change 1 * _ = _
  exact one_mul _

end RoutingISA.CellDispatch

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

/-- Outside the destination interval the final memory agrees with its input. -/
theorem outputMemory_outside (m : Memory w) (d a : ℕ) (xs : List (List Bool))
    (h : a < d ∨ d+xs.length ≤ a) : outputMemory m d xs a = m a := by
  induction xs generalizing d m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [outputMemory, ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- The output word at each coordinate is the decoded little-endian value of exactly
its own `width` bits, including when the width is zero. -/
theorem outputMemory_word (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ) (hi : i < xs.length) :
    outputMemory m d xs (d+i) = word w (value xs[i]) := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [outputMemory,outputMemory_outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      simpa [outputMemory,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (Function.update m d (word w (value b))) (d+1) i hi'

/-- The raw value fits without truncation under the checked machine-width condition. -/
theorem outputMemory_word_val (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ)
    (hi : i < xs.length) (hfit : xs[i].length ≤ w) :
    (outputMemory m d xs (d+i)).val = value xs[i] := by
  rw [outputMemory_word m d xs i hi]
  exact word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) hfit))

/-- On a disjoint bounded layout and a canonical bit stream the physical instruction
table decodes every broadcast word. Registers outside the documented ABI scratch
are preserved and the event record has no private guesses or sign changes. -/
theorem pack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (xs : List (List Bool)) {p d width : ℕ} (hp : (s 50).val = p) (hd : (s 53).val = d)
    (hc : (s 51).val = xs.length) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hwidth : width ≤ w) (hwords : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac pack s m es t (outputMemory m d xs) ∧
      TraceOK es [] (ticks xs.length width) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  obtain ⟨es,t,guard,ht,hp₁⟩ := widthGuard_runs pub mac s m hone (hw ▸ hwidth)
  let u := Function.update t (54 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 54 0) t m [tick w] u m := Runs.localStep _ rfl rfl
  have hu (j : Reg) (h : j ∉ [54,60,61]) : u j = s j := by
    simp at h
    simp [u,h,hp₁ j (by simp [h])]
  obtain ⟨fs,z,run,hfs,hp₂,hz,hz'⟩ := wordsLoop_runs pub mac u m xs
    ((congrArg Fin.val (hu 50 (by decide))).trans hp) ((congrArg Fin.val (hu 53 (by decide))).trans hd)
    (i := 0) (by simp [u]) ((congrArg Fin.val (hu 51 (by decide))).trans hc)
    ((congrArg Fin.val (hu 52 (by decide))).trans hw) ((congrArg Fin.val (hu 63 (by decide))).trans hone)
    (Nat.zero_add _) hwords hfit hdfit hsep hb
  refine ⟨_,z,.seq guard (.seq init run),?_,?_,hz,hz'⟩
  · have h₁ : TraceOK [tick w] [] 1 := by simp [TraceOK,tick]
    simpa [ticks,hw,Nat.add_assoc] using ht.append (h₁.append hfs)
  · intro j hj
    apply (hp₂ j hj).trans
    apply hu
    simp [scratch] at hj
    simp [hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand storeAll storeAll_before)

/-- Runtime sizes and the fresh starting address for the tally workspace. -/
structure Arena where
  /-- First word after existing source buffers, including selected cube IDs. -/
  fresh : ℕ
  /-- Start of the subtotal fields in the common prefix. -/
  raw : ℕ
  /-- Number of parameters and gadget coordinates combined. -/
  dim : ℕ
  /-- Number of local weighted-use and checked scalar-count operands. -/
  count : ℕ
  /-- Number of teams sharing the common prefix. -/
  teams : ℕ
  /-- This team's position in the common prefix. -/
  team : ℕ
  /-- Fixed bit width of each common subtotal. -/
  width : ℕ

/-- A packed allocation of the four word arrays used by the tally table. -/
def Arena.frame (a : Arena) : Frame :=
  let localBase := a.fresh+2*a.count
  let claims := localBase+a.dim
  let totals := claims+a.teams*a.dim+a.dim
  {dim := a.dim, teams := a.teams,claims := claims,totals := totals,localBase := localBase,
   records := a.fresh,count := a.count,rawBits := a.raw,team := a.team,width := a.width}

/-- Address range for the Fourier query's little-endian bits. -/
def Arena.bitFrame (a : Arena) (w : ℕ) : DiagonalTallyUnpack.Frame :=
  {src := a.frame.totals, width := w, dst := a.frame.totals+a.dim+1,total := a.dim*w}

/-- The only initial bounds on the new memory and the common prefix. -/
structure Arena.Fits (a : Arena) (w directory : ℕ) : Prop where
  /-- Initial directory precedes the first writable output. -/
  dir : directory+45 ≤ a.fresh
  /-- Raw subtotal bits are already in the common header. -/
  raw : a.raw+(a.teams*a.dim)*a.width ≤ a.fresh
  /-- The end sentinel of the last allocated array fits. -/
  room : (a.bitFrame w).dst+a.dim*w < 2^w
  /-- This team's rectangular row exists. -/
  team : a.team<a.teams
  /-- The broadcast loop counter fits even for a zero-dimensional table. -/
  teams : a.teams<2^w
  /-- Common fields fit in a physical word. -/
  width : a.width≤w
  /-- Physical serialization has a positive digit width. -/
  positive : 0<w

variable {w : ℕ}

end DiagonalTallyRAM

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

/-- Concrete arguments to the table at a vertex of this physical packet. -/
def packetEntry (D b s : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    TableEntry n b h K s := ⟨u,v,packetRow D b s u v (fun i => z i.val) (fun i => x i.val)⟩

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalRoutedTallies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped BigOperators Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
variable (tags : N.Tables (Entry (Fin H) (Fin U))) (x : Ports bits)
variable (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
variable (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
variable (a : Path N cell n d blocks b h K s)

/-- Current processor team that reads the use bit of one weighted unary occurrence. -/
def routedPowerOwner (i : PowerSlot (Fin T) (Fin H) B) : Fin T :=
  pathOwner label team a (.inl (words.site i))

/-- Increment of a natural parameter subtotal from this actual original power slot. -/
noncomputable def routedPower (i : PowerSlot (Fin T) (Fin H) B) (p : Fin H) : ℕ :=
  slotPower i (words.localUse (pathEdges slot a) (fun _ j => x j.val) i.1 i.2.1 i.2.2) p

/-- The owner's parameter subtotal is a natural sum over the occurrences in its
current host cells, including repeated powers with the same parameter and place. -/
noncomputable def routedParameterRow (t : Fin T) (p : Fin H) : ℕ :=
  ∑ i : {i : PowerSlot (Fin T) (Fin H) B // routedPowerOwner tags words label team a i = t},
    routedPower slot tags x words a i.val p

omit [Fintype Cell] in
/-- All parameter rows together recover the exponent of the original batch-indexed
tally. Several batches' powers at a given place can have the same physical owner. -/
theorem sum_routedParameterRow (p : Fin H) :
    (∑ t, routedParameterRow slot tags x words label team a t p) =
      (pathTally slot tags x pos words label team a).exponents p := by
  unfold routedParameterRow
  rw [Fintype.sum_fiberwise (routedPowerOwner tags words label team a) (fun i => routedPower slot tags x words a i p)]
  simp only [PowerSlot,Fintype.sum_prod_type,routedPower,slotPower,Finsupp.single_apply,
    pathTally,PowerWords.localTally,Diagonal.Tally.exponents,Diagonal.batchExponent,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q = p
  · subst q; simp
  · simp [hq]

/-- Natural rows used by the RAM subtotal broadcast: the original unary choices
grouped by their current owners, followed by all host and cube gadget counts. -/
noncomputable def physicalRow (t : Fin T) : Fin (H+U) → ℕ :=
  Fin.append (routedParameterRow slot tags x words label team a t)
    ((pathTally slot tags x pos words label team a).counts t)

omit [Fintype Cell] in
/-- The summed natural subtotal words from all physical teams are the parameter
exponents and scalar counts used by the residue entry computation. -/
theorem sum_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot tags x pos words label team a t j) =
      ∑ t, DiagonalTallyRAM.tallyRow (pathTally slot tags x pos words label team a) t j := by
  refine Fin.addCases ?_ ?_ j
  · intro p
    simp only [physicalRow,Fin.append_left]
    exact (sum_routedParameterRow slot tags x pos words label team a p).trans
      (DiagonalTallyRAM.tallyRow_parameter _ _).symm
  · intro g
    simp only [physicalRow,Fin.append_right,DiagonalTallyRAM.tallyRow]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateTape UniversalMachine Filter
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

omit [Field F] [Fintype F] in
/-- Decoding synchronized track heads reads precisely the original symbols. -/
theorem symbols_tracks (A : Alphabet Γ g) (ts : Fin m → SymbolTape Γ) :
    symbols A (heads (tracks A ts)) = fun i => (ts i).head := by
  funext i
  simpa only [symbols,heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using A.read_bits (ts i).head

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProcessorWeightPrivate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP.RAMTape TeamSite TeamPrivateTape TeamPrivateFragment

variable {Q Γ : Type} {m g d : ℕ} {F : Type*} [Field F] [Fintype F]

omit [Field F] [Fintype F] in
/-- The field-valued native observation is the same on symbol tapes and their synchronized tracks. -/
theorem trackReturn_eq (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m)
    (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    trackReturn (trackTable M.alphabet M.table) (fun q h b => w q (symbols M.alphabet h) b)
      f q (tracks M.alphabet ts) bs =
      FieldSelect.nativeReturn M.table M.alphabet.blank w f q ts bs := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    have sym := symbols_tracks M.alphabet ts
    change (fun i : Fin m => M.alphabet.read (fun j => heads (tracks M.alphabet ts) (finProdFinEquiv (i,j)))) =
      (fun i => (ts i).head) at sym
    cases h : M.table q (fun i => (ts i).head) with
    | halt ok sg => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,symbols_tracks]
    | one c => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,tracks_apply]; exact ih ..
    | two l r =>
      cases bs with
      | nil => simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h]
      | cons b bs =>
        cases b <;> simp only [trackReturn,FieldSelect.nativeReturn,trackTable,sym,h,Bool.false_eq_true,
          ite_false,ite_true,tracks_apply] <;> exact ih ..

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM ExactQuantumFactoring

theorem room {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    2*payload.length+1 ≤ wordCount w payload * w ∧
      wordCount w payload * w < 2*payload.length+1+w := by
  let l := 2*payload.length+1
  have h := Nat.div_add_mod (l+w-1) w
  rw [Nat.mul_comm] at h
  have hmod := Nat.mod_lt (l+w-1) hw
  change l ≤ (l+w-1)/w*w ∧ (l+w-1)/w*w < l+w
  omega

theorem firstWord_bits (w : ℕ) (bs : List Bool) (hw : w ≤ bs.length) :
    List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) = bs.take w := by
  have val (j : Fin w) : (firstWord w bs).val.testBit j.val = bs[j.val]?.getD false := bitsValue_bit _ j
  apply List.ext_getElem
  · simp [Nat.min_eq_left hw]
  · intro j h₁ _
    have hj : j < w := by simpa using h₁
    simp [val, List.getElem?_eq_getElem (hj.trans_le hw)]

theorem unpack_blocks (w n : ℕ) (bs : List Bool) (fit : bs.length = n*w) :
    TeamPrivateCall.inputBits (blocks w n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    have h : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst bs
    rfl
  | succ n ih =>
    rw [Nat.succ_mul] at fit
    change List.ofFn (fun j : Fin w => (firstWord w bs).val.testBit j.val) ++
      TeamPrivateCall.inputBits (blocks w n (bs.drop w)) = bs
    rw [firstWord_bits w bs (by omega), ih _ (by simp [fit]), List.take_append_drop]

/-- The genuine private input operation recovers every prefix marker, digit and padding bit. -/
theorem inputBits_pack {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    TeamPrivateCall.inputBits (pack w payload) =
      frameBits payload ++ List.replicate (padding w payload) false := by
  apply unpack_blocks
  simp only [List.length_append, List.length_replicate, frame_length, padding]
  have h := (room hw payload).1
  omega

/-- On the actual word burst the fixed parser consumes the input, leaves the ordered
payload in the destination, and takes at most three steps per input bit. -/
theorem decode_packed {K : Type} [DecidableEq K] {src dst : K} (different : src ≠ dst)
    {w : ℕ} (hw : 0 < w) (payload : List Bool) (s : VPVNP.RAMTape.Stacks K)
    (input : s src = TeamPrivateCall.inputBits (pack w payload)) (empty : s dst = []) :
    ∃ t ≤ 3*((pack w payload).length*w), (decode src dst).Runs t s
      (Function.update (Function.update s src []) dst payload) := by
  refine ⟨_,?_,decode_run different payload (padding w payload) s (input.trans (inputBits_pack hw payload)) empty⟩
  have n := TeamPrivateCall.inputBits_length (pack w payload)
  rw [inputBits_pack hw, List.length_append, frame_length, List.length_replicate] at n
  omega

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.RAMTape

/-- Reversing the completed private stream consumes two stack steps per bit and one exit. -/
theorem reverseStream_run (bits : List Bool) :
    reverseStream.Runs (2*bits.length + 1) (io [] [] bits.reverse) (io bits [] []) := by
  apply Fragment.runs_plain
  simpa [io] using VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := IO.out) (dst := IO.row)
    (by decide) (io [] [] bits.reverse) (io bits [] []) rfl (by simp [io]) (by
      intro k ho hr
      cases k <;> simp_all [io])

/-- The exact preparation cost adds decoder and generator steps to the private reverse sweep. -/
theorem prefix_run (decode generate : Fragment IO) {wire payload bits : List Bool} {a b : ℕ}
    (parse : decode.Runs a (io [] wire []) (io payload [] []))
    (expand : generate.Runs b (io payload [] []) (io [] [] bits.reverse)) :
    (prepare decode generate).Runs (a + (b + (2*bits.length+1))) (io [] wire []) (io bits [] []) :=
  Fragment.runs_seq _ _ parse (Fragment.runs_seq _ _ expand (reverseStream_run bits))

theorem bytePort_injective (prep : Fragment IO) : Function.Injective (bytePort prep) := by
  intro x y h; cases x <;> cases y <;> simp_all [bytePort]

theorem installed (prep : Fragment IO) (bits : List Bool) :
    installStacks (bytePort prep) (prep.bank (io bits [] [])) (CellMacro.bank bits [] []) =
      prep.bank (io bits [] []) := by
  apply installStacks_eq (bytePort_injective prep)
  intro k; cases k <;> rfl

/-- One complete finite signed table, with a deterministic front end and genuine fresh
choices in its bytecode. Its signed sum on a compact description is the cell value. -/
theorem stack_value (prep : Fragment IO) (wire : List Bool) (ops : List CellMacro.Op)
    {cost clock : ℕ} (compiled : prep.Runs cost (io [] wire []) (io (CellMacro.stream ops) [] []))
    (time : cost + CellMacro.budget ops ≤ clock) :
    StopsWithin (program prep) clock (.inl prep.body.body.entry) (prep.bank (io [] wire [])) ∧
      TeamStack.paths (program prep) (negative prep) clock (.inl prep.body.body.entry)
        (prep.bank (io [] wire [])) = CellMacro.value ops ⟨true,false⟩ [] := by
  let available := clock-cost
  have clockEq : clock = available + cost := by dsimp [available]; omega
  have room : CellMacro.budget ops ≤ available := by dsimp [available]; omega
  have prepRun := TeamLink.routine_id compiled (program prep) Sum.inl (.inr byteStart) (fun _ => rfl)
  have vm := CellMacro.execute ops ⟨true,false⟩ [] available room
  have stop := (stopsWithin_lift (target := program prep) (bytePort prep) (bytePort_injective prep)
    Sum.inr (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl)
    available byteStart (CellMacro.bank (CellMacro.stream ops) [] [])).2 vm.1
  have count := TeamGuard.paths_lift (target := program prep) (neg := CellMacro.negative)
    (neg' := negative prep) (bytePort prep) (bytePort_injective prep) Sum.inr
    (prep.bank (io (CellMacro.stream ops) [] [])) (fun _ => rfl) (fun _ => rfl) available
    byteStart (CellMacro.bank (CellMacro.stream ops) [] [])
  rw [installed] at stop count
  rw [clockEq, prepRun.stopsWithin_iff, TeamGuard.runs_paths prepRun]
  exact ⟨stop, count.trans vm.2⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyOperandWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Physical state after the reference words followed by all five-word descriptors. -/
def Frame.image (f : Frame) (k : Kind) (m : ℕ → ℕ) : ℕ → ℕ :=
  written f.descriptors (f.field k) (written f.refs (f.refValue k) m (f.nrefs k)) (5*f.nrows k)

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuardsDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- The two scratch-management loops require just one control level;
neither wraps the profile checker in another loop. -/
theorem localFlags_fitsDepth {d h : ℕ} (len : ℕ) (s : Stmt) (hs : s.FitsDepth d h) (hh : 0 < h) :
    (localFlags len s).FitsDepth d h := by
  simpa only [localFlags, Stmt.FitsDepth, depth, Nat.zero_le, true_and, and_true, hh] using hs

/-- A single record has uniform depth for the fixed cell decoder. -/
theorem recordGuard_fitsDepth (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).FitsDepth 8 3 := by
  cases r with
  | zero c l p =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.FitsAddr, Port.expr, depth]
  | equal c l p q =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.equal_fitsAddr, Term.FitsAddr, Port.expr, depth]
  | profile c p w hist routes =>
    exact localFlags_fitsDepth _ _ (Profile.profileGen_fitsDepth ..) (by decide)
  | box id base copies stride => exact Term.guard_fitsDepth (.lit _) trivial _

/-- Sequential composition of arbitrarily many public records preserves the
fixed decoder depths, including each profile's flag initialization and disposal. -/
theorem Directory.recordGuards_fitsDepth (D : Directory) :
    D.recordGuards.FitsDepth 8 3 := by
  apply sequence_fitsDepth
  intro s hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  exact recordGuard_fitsDepth D.boxes r

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)
open OAI.Computability.BorderVNP.CellSparse.Profile (wordIs_fitsAddr)

theorem rowTest_fitsAddr {α : Type} (off : NatExpr) (w : List ℕ) (p : α → Bool)
    (rows : List α) {d : ℕ} (hd : depth off + 2 ≤ d) :
    (rowTest (tableWires off w) p rows).FitsAddr d := by
  apply Term.any_fitsAddr
  intro t ht
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  simp [depth]; omega

/-- All reads of a factor's presence test have bounded arithmetic depth. -/
theorem factorPass_fitsAddr (off copy : NatExpr) (f : Factor) {d : ℕ}
    (ho : depth off + 2 ≤ d) (hc : depth copy + 4 ≤ d) : (factorPass off copy f).FitsAddr d := by
  cases f with
  | truth w r => exact rowTest_fitsAddr off w id r ho
  | sign w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | gadget w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | unary i p =>
    rw [factorPass, Term.equal_fitsAddr]
    simp [Term.FitsAddr, Port.expr, depth]; omega

/-- The sign test has the same wire addressing as the presence test. -/
theorem factorSign_fitsAddr (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSign off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

/-- Testing a gadget position requires only two additional address-expression levels. -/
theorem factorSelect_fitsAddr (off : NatExpr) (id : ℕ) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSelect off id f).FitsAddr d := by
  cases f with
  | gadget w r => exact rowTest_fitsAddr off w (fun a => decide (a = id)) r ho
  | _ => trivial

/-- The range check uses the same address depth as the identifier test. -/
theorem rangeTerm_fitsAddr (limit : ℕ) (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (rangeTerm limit off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

theorem fragment_depth (b : BoxBlock) (start : ℕ) (body : FactorBody) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (b.fragment start body).FitsDepth d h := by
  refine ⟨hh, Nat.zero_le _, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨fj, _, rfl⟩ := List.mem_map.mp hs
  exact hb _ _ _ _ (by simp [depth]) (by simp [depth]) rfl

/-- A public box descriptor adds one loop, its generated offset has depth two, and its
global row index has depth three. Sequences of such blocks require no additional levels. -/
theorem sweep_fitsDepth (body : FactorBody) (blocks : List BoxBlock) (start : ℕ) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (sweep body blocks start).FitsDepth d h := by
  induction blocks generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨fragment_depth b start body hh hb, ih _⟩

/-- The full signed factor sweep fits the fixed generator. -/
theorem factorSweep_fitsDepth (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : depth a + 2 ≤ 8 := by simp [a, depth]; omega
  exact ⟨Term.guard_fitsDepth _ (factorPass_fitsAddr a i (f.shift aux) ha (by omega)) _,
    Term.emit_fitsDepth _ (factorSign_fitsAddr a (f.shift aux) ha) _ _, trivial⟩

/-- A private range guard consumes just the box loop, independently of table dimensions. -/
theorem Directory.rangeGuard_fitsDepth (D : Directory) : D.rangeGuard.FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f _ off _ _ hoff _
  exact Term.guard_fitsDepth _ (rangeTerm_fitsAddr _ off f (by omega)) _

/-- Box-copy traversal plus the count-row loop and comparison fit the decoder's three levels. -/
theorem Gadget.steps_fitsDepth (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i hj hoff _
  apply Prefix.stepGen_fitsDepth _ _ _ _ (by omega) _ (by decide)
  apply factorSelect_fitsAddr
  simp [depth]
  omega

end CellSparse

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

/-- Neither packet setup nor its fixed scalar construction emits signed events or private choices. -/
theorem packet_unsigned (n b h K s : ℕ) : (packet n b h K s).unsigned = true := by
  simp only [packet,Code.unsigned,show single.unsigned = true by decide,
    show packetRadices.unsigned = true by decide,parameters_unsigned,Bool.and_true]

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Constants

theorem candidates (n : ℕ) :
    (Owned.packetCandidate n).unsigned = true ∧ (Owned.singleCandidate n).unsigned = true ∧
    (Owned.packetCandidate n).withoutAccept = true ∧ (Owned.singleCandidate n).withoutAccept = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Owned.packetCandidate n).unsigned && true) = true ∧ (Owned.singleCandidate n).unsigned = true ∧
      ((Owned.packetCandidate n).withoutAccept && true) = true ∧ (Owned.singleCandidate n).withoutAccept = true
    simpa only [Bool.and_true] using ih

/-- The singleton tally uses positive, choice-free instructions. -/
theorem diagonalTally_unsigned (n : ℕ) : (SingleTally.oriented n).unsigned = true := by
  change ((Owned.singleCandidate n).unsigned && true) = true
  simp [(candidates n).2.1]

/-- The complete strict tally uses positive, choice-free instructions. -/
theorem strictTally_unsigned (n : ℕ) : (DeclaredRow.strict n).unsigned = true := by
  change (((Owned.packetCandidate n).unsigned && true) &&
    ((SingleTally.oriented n).unsigned && (SingleTally.oriented n).unsigned)) = true
  simp [(candidates n).1,diagonalTally_unsigned]

theorem setupUnsigned (n b h K s : ℕ) : (setup n b h K s).unsigned = true := by
  simp (config := {decide := true}) [setup,prime,metadata,pushLiteral,OwnedRowSetup.parameters_unsigned,
    Code.block,Code.unsigned,(literal_unsigned _).1]

/-- The complete strict-row verifier emits only unsigned, choice-free events. -/
theorem strictChecked_unsigned (n b h K s : ℕ) : (strictChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((DeclaredRow.strict n).unsigned && true))) = true
  simp [setupUnsigned,strictTally_unsigned]

/-- The complete diagonal-row verifier emits only unsigned, choice-free events. -/
theorem diagonalChecked_unsigned (n b h K s : ℕ) : (diagonalChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((SingleTally.oriented n).unsigned && true))) = true
  simp [setupUnsigned,diagonalTally_unsigned]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBranchPrimitives
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment
open VPVNP.RAMTape
open Structured

variable {K : Type} [DecidableEq K]

/-- The checked clearing loop costs at most four instructions per bit and two at termination. -/
theorem clearStack_run (k : K) (s : Stacks K) :
    ∃ t ≤ 4*(s k).length+2, (clearStack k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, run⟩ := erase_run k s
  exact ⟨t, by omega, run⟩

/-- The empty branch begins with the original bank, costing only the test instruction. -/
theorem ifEmpty_empty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k = []) (h : zero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+1) s u := by
  apply OAI.Computability.BorderVNP.CellMacro.Structured.test_empty (s := (ifEmpty k zero nonzero).bank s) (v := (ifEmpty k zero nonzero).bank u)
    (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = [] from hs)
  apply zero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- Testing a nonempty stack costs the pop and its restoring push; the called
fragment sees exactly the original state regardless of the leading bit. -/
theorem ifEmpty_nonempty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k ≠ []) (h : nonzero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+2) s u := by
  obtain ⟨bit, rest, hb⟩ := List.exists_cons_of_ne_nil hs
  have branch : (nonzero.body.onPorts (Sum.map id Sum.inr)).Runs t
      ((ifEmpty k zero nonzero).bank s) ((ifEmpty k zero nonzero).bank u) := by
    apply nonzero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl
  rw [show t+2 = 1+t+1 by omega]
  cases bit with
  | false => exact OAI.Computability.BorderVNP.CellMacro.Structured.test_false (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = false :: rest from hb) branch
  | true => exact OAI.Computability.BorderVNP.CellMacro.Structured.test_true (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = true :: rest from hb) branch

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

theorem two_right (x y : List Bool) : two x y 1 = y := rfl

theorem setFirst (x y z : List Bool) : Function.update (two x y) 0 z = two z y := by
  funext i; fin_cases i <;> simp [two]

theorem setSecond (x y z : List Bool) : Function.update (two x y) 1 z = two x z := by
  funext i; fin_cases i <;> simp [two]

theorem prepBody_run (b : Bool) (x y : List Bool) :
    (prepBody b).Runs 2 (two x y) (two x (true :: b :: y)) := by
  apply Routine.Runs.followedBy (u := two x (b :: y)) (n := 1) (m := 1)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 b (two x y)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 true (two x (b :: y))

theorem tags_append (x y : List Bool) : tags (x++y) = tags x ++ tags y := by
  induction x with | nil => rfl | cons b x ih => simp [tags, ih]

theorem frame_eq (x : List Bool) : FieldDecoder.frame x = tags x ++ [false] := by
  induction x with | nil => rfl | cons b x ih => simp [FieldDecoder.frame, tags, ih]

theorem prepLoop_run (x y : List Bool) :
    prepLoop.Runs (3*x.length+1) (two x y) (two [] (tags x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact Routine.Runs.popLoop_empty _ _ _ _ (show two [] y 0 = [] from rfl)
  | cons b x ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*x.length+3+1 = 1+2+(3*x.length+1) by omega,
      List.reverse_cons, tags_append, List.append_assoc]
    have body := prepBody_run b x y
    have pop : Function.update (two (b::x) y) 0 x = two x y := setFirst ..
    cases b
    · exact Routine.Runs.popLoop_false_continue (s := two (false::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)
    · exact Routine.Runs.popLoop_true_continue (s := two (true::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)

theorem prep_run (xs : List Bool) : prep.Runs (1+(3*xs.length+1)) (two xs [])
    (two [] (FieldDecoder.frame xs.reverse)) := by
  rw [frame_eq]
  apply Routine.Runs.followedBy (u := two xs [false])
  · simpa only [setSecond,two_right] using Routine.runs_push 1 false (two xs [])
  · exact prepLoop_run xs [false]

theorem magnitude_append (xs ys : List Bool) (a : ℕ) :
    FieldDecoder.magnitude a (xs++ys) = FieldDecoder.magnitude (FieldDecoder.magnitude a xs) ys := by
  induction xs generalizing a with | nil => rfl | cons b xs ih => exact ih (2*a+b.toNat)

theorem magnitude_reverse (xs : List Bool) :
    FieldDecoder.magnitude 0 xs.reverse = wordValue xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons, magnitude_append, ih]
    cases b <;> simp [FieldDecoder.magnitude, wordValue, Nat.add_comm]

variable {K : Type} [DecidableEq K]

/-- The true number of loop iterations is decoded privately at cost proportional to the
digit length times the local trip count, including a zero bound. -/
theorem loopBound_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (a : ℕ)
    (hs : s src = a.bits) (ht : s dst = []) :
    ∃ d ≤ (7*a+8)*a.bits.length+3, (loopBound src dst).Runs d s
      (Function.update (Function.update s src []) dst (List.replicate a true)) := by
  let xs := a.bits
  have hm : FieldDecoder.magnitude 0 xs.reverse = a := (magnitude_reverse xs).trans (wordValue_bits a)
  have clock := FieldDecoder.steps_le 0 xs.reverse
  rw [hm, List.length_reverse] at clock
  refine ⟨(1+(3*xs.length+1))+FieldDecoder.steps 0 xs.reverse, ?_, ?_⟩
  · dsimp only [xs] at *
    rw [show 7*a+8 = 3+(7*a+5) by omega, Nat.add_mul]; omega
  apply FiniteRoutine.Runs.followedBy (t := middle s src xs)
  · have hp : Function.Injective (ports src) := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [ports]
    apply prep.runs_onPorts_framed hp (prep_run xs)
    · intro i; fin_cases i
      · exact hs
      · rfl
    · intro i; fin_cases i
      · exact Function.update_self ..
      · rfl
    · intro j hj
      rcases j with (k | b)
      · have hn : k ≠ src := fun he => hj 0 (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b with | true => rfl | false => exact (hj 1 rfl).elim
  · have r := FieldDecoder.run xs.reverse [] 0
    rw [List.append_nil, hm] at r
    have hp : Function.Injective (fieldPorts dst) := by
      intro i j h; cases i <;> cases j <;> simp_all [fieldPorts]
    have hn : ∀ q, finished q = true → (FieldDecoder.code q).returns = true := by
      intro q h; cases q <;> simp_all [finished, FieldDecoder.code, StackOp.returns]
    apply FiniteRoutine.runs_ofStackCode_framed (ports := fieldPorts dst) (normal := finished)
      hp rfl rfl hn r
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact (Function.update_of_ne hd.symm ..).trans ht
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact Function.update_self ..
    · intro j hj
      rcases j with (k|b)
      · have hn : k ≠ dst := fun he => hj .count (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b
        · exact (hj .input rfl).elim
        · exact (hj .scratch rfl).elim

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopIteration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

theorem Frame.update_store (f : Frame) (k : Ports) (w : List Bool) :
    Function.update f.store k w = (f.set k w).store := by
  funext i
  rcases k with k | k <;> rcases i with i | i <;> cases k <;> cases i <;> simp [store,set]

theorem childPorts_inj : Function.Injective childPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [childPorts]

/-- One iteration runs its child on the current index and leaves the next canonical index,
including at a binary carry. The saved body and all remaining iteration markers survive. -/
theorem iteration_run (child : Fragment IO) (body env out newOut remain : List Bool)
    (i : ℕ) {t : ℕ} (hchild : child.Runs t (io body (codeWord i.bits ++ env) out)
      (io [] (codeWord i.bits ++ env) newOut)) :
    let f : Frame := {row := body,env := env,out := out,remaining := remain,index := i.bits}
    ∃ d ≤ overhead body env i + t,
      (iteration child).Runs d f.store ({f with out := newOut, index := (i+1).bits}).store := by
  intro f
  let f₁ : Frame := {f with callRow := body}
  let f₂ : Frame := {f₁ with callEnv := env}
  let f₃ : Frame := {f₂ with temp := i.bits}
  let f₄ : Frame := {f₃ with temp := [], callEnv := codeWord i.bits ++ env}
  let f₅ : Frame := {f₄ with callRow := [], out := newOut}
  let f₆ : Frame := {f₅ with callEnv := []}
  obtain ⟨a,ha,ra⟩ := Fragment.copyWord_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .callRow) (by simp) f.store
  rw [Frame.update_store] at ra
  obtain ⟨b,hb,rb⟩ := Fragment.copyWord_run (src := (Sum.inl IO.env : Ports)) (dst := .inr .callEnv) (by simp) f₁.store
  rw [Frame.update_store] at rb
  obtain ⟨c,hc,rc⟩ := Fragment.copyWord_run (src := (Sum.inr Aux.index : Ports)) (dst := .inr .temp) (by simp) f₂.store
  rw [Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := Fragment.prepend_run (src := (Sum.inr Aux.temp : Ports)) (dst := .inr .callEnv) (by simp) f₃.store
  rw [Frame.update_store,Frame.update_store] at rd
  have re : (child.mount childPorts).Runs t f₄.store f₅.store := by
    apply child.runs_mount childPorts_inj hchild
    · intro k; cases k <;> rfl
    · intro k; cases k <;> rfl
    · intro k hk
      rcases k with k|k <;> cases k <;> first | rfl | exact (hk .out rfl).elim | exact (hk .row rfl).elim
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .callEnv) f₅.store
  rw [Frame.update_store] at rg
  obtain ⟨j,hj,rj⟩ := Fragment.advance_run (.inr .index) f₆.store i rfl
  rw [Frame.update_store] at rj
  refine ⟨a+(b+(c+(d+(t+(g+j))))), ?_, ?_⟩
  · simp only [Frame.store, f, f₁, f₂, f₃, f₄, f₅, List.length_nil, mul_zero, add_zero,
      List.length_append, codeWord_length] at ha hb hc hd hg
    unfold overhead
    omega
  · exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ re (Fragment.runs_seq _ _ rg rj)))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedPacketRowInverse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

theorem program_native (ms : List Mode) : (program ms).nativeOnly = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    exact Bool.and_eq_true_iff.mpr ⟨by cases m <;> decide,ih⟩

/-- The complete packet scan and its dispatch table contain only native instructions. -/
theorem loop_nativeOnly (n b h K s : ℕ) :
    (rowLoop (packetCandidate n) (ownedPacket n b h K s)).nativeOnly = true := by
  have prepare := (packetCandidate n).nativeOnly_of_unsigned (packetCandidate_frame n).1
  have first : (ownedPrefix n K h).nativeOnly = true := by
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨by decide,program_native _⟩,decodeOwner.nativeOnly_of_unsigned (by decide)⟩
  have tail : (scatterPacket n b h K s).nativeOnly = true := dispatch_nativeOnly _ (fun _ _ _ => program_native _)
  simp only [rowLoop,ownedPacket,Code.nativeOnly,prepare,first,tail,Bool.and_self]

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactPacketSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator VPVNP.RAMTape

theorem updateSpare (r e o z v : List Bool) : Function.update (bank r e o z) scratch v =
    bank r e o v := by funext k; cases k <;> simp [scratch,bank]
theorem updateOut (r e o z v : List Bool) : Function.update (bank r e o z) out v =
    bank r e v z := by
  funext k; cases k with
  | inr u => simp [out,bank]
  | inl j => cases j <;> simp [out,bank,io]

theorem emitBit_run (b : Bool) (r e o z : List Bool) :
    (emitBit b).Runs 2 (bank r e o z) (bank r e (b::false::o) z) := by
  have h := Routine.runs_push out false (bank r e o z)
  rw [updateOut] at h
  have h' := Routine.runs_push out b (bank r e (false::o) z)
  rw [updateOut] at h'
  exact h.followedBy h'

theorem emit_run (r e : List Bool) (z o : List Bool) :
    emitLiterals.Runs (3*z.length+1) (bank r e o z)
      (bank r e ((stream (z.map Op.literal)).reverse ++ o) []) := by
  induction z generalizing o with
  | nil => exact Routine.Runs.popLoop_empty scratch (fun _ => true) (emitBit false) (emitBit true) rfl
  | cons b z ih =>
    have h : (stream ((b::z).map Op.literal)).reverse ++ o =
        (stream (z.map Op.literal)).reverse ++ b::false::o := by
      simp [stream,Op.bits,List.append_assoc]
    rw [h,show 3*(b::z).length+1 = 1+2+(3*z.length+1) by simp; omega]
    apply Routine.Runs.popLoop_continue scratch (fun _ => true) (emitBit false) (emitBit true) (b := b) (hstack := rfl) (hrep := rfl) _ (ih _)
    rw [updateSpare]
    cases b <;> exact emitBit_run _ _ _ _ _

/-- Seeding costs five private stack steps per real external bit plus two terminating pops. -/
theorem seed_run (ext description acc : List Bool) :
    seed.Runs (5*ext.length+2) (bank ext description acc [])
      (bank [] description ((stream (ext.reverse.map Op.literal)).reverse ++ acc) []) := by
  have rev := VPVNP.EvaluatorRadixDivision.reverseOnto_runs (src := row) (dst := scratch)
    (by decide) (bank ext description acc []) (bank [] description acc ext.reverse) rfl (by simp [bank,row,scratch,io])
    (by intro k a b; cases k with
        | inl j => cases j <;> simp_all [bank,row,io]
        | inr u => cases u; exact (b rfl).elim)
  have fill := emit_run [] description ext.reverse acc
  rw [List.length_reverse] at fill
  change (VPVNP.EvaluatorRadixDivision.reverseOnto row scratch).Runs (2*ext.length+1) _ _ at rev
  rw [show 5*ext.length+2 = (2*ext.length+1)+(3*ext.length+1) by omega]
  exact Fragment.runs_plain (rev.followedBy fill)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPayloadBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing
open scoped BigOperators Classical

variable {D : ℕ} {P Param Gadget : Type*} {bits : P → ℕ} {N M : Network D P bits}

/-- The physical expanded payload at this box accounts for every scalar
occurrence at any assignment of its local wires and external inputs. -/
def PayloadBound (tags : N.Tables (Entry Param Gadget)) (payload : N.Site → ℕ) : Prop :=
  ∀ v z x g, (counters (tags v z x)).2 g ≤ payload v

/-- Moving a box and its payload through the same actual storage bijection
preserves the occurrence bound for all local choices. -/
theorem PayloadBound.stored {tags : N.Tables (Entry Param Gadget)} {payload : N.Site → ℕ}
    (h : PayloadBound tags payload) (save : Storage N M) :
    PayloadBound (save.tables tags) (payload ∘ save.site.symm) := fun v _ _ g => h (save.site.symm v) _ _ g

namespace PowerWords

variable {b : ℕ} {Team Extra : Type*} [Fintype Team] [Fintype Param] [Fintype Extra]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N) (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- Summing the owners' scalar subtotals counts every host box and each
additional cube site once, for any selector-dependent assignment of owners. -/
theorem counts_le_payload {payload : N.Site → ℕ} (h : PayloadBound tags payload)
    (single : ∀ i g, (counters (extra i)).2 g ≤ 1) (g : Gadget) :
    (∑ t, (words.localTally edges ports extra owner).counts t g) ≤
      (∑ v, payload v) + Fintype.card Extra := by
  let val := fun i : N.Site ⊕ Extra =>
    (counters (i.elim (fun v => tags v (edges v) (ports v)) extra)).2 g
  change (∑ t, ∑ i : {i : N.Site ⊕ Extra // owner i = t}, val i.val) ≤ _
  rw [Fintype.sum_fiberwise owner val,Fintype.sum_sum_type]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun v _ => h v _ _ g
  · change (∑ i : Extra, (counters (extra i)).2 g) ≤ Fintype.card Extra
    calc
      _ ≤ ∑ _ : Extra, (1 : ℕ) := Finset.sum_le_sum fun i _ => single i g
      _ = _ := by simp

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalGroupedCopies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing
open scoped Classical BigOperators

variable {D copies exp : ℕ} {Team Param Gadget P A H : Type}
    [Fintype Team] [Fintype Param] [Fintype H]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Installation through equality of the directory preserves all local reads. -/
theorem castLayout_tensor {E : Type*} [CommSemiring E] (eqn : N = M) (t : Tracked Team Param Gadget exp N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.castLayout eqn).valued values).tensor x = (t.valued values).tensor x := by cases eqn; rfl

variable {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Summation over the independent private bits inside one bundle gives the
product of the original single-copy contractions at the addressed lane words. -/
theorem sum_groupedCopies {E : Type*} [CommSemiring E] (values : Gadget → E)
    (x : Ports (fun a => copies*width a)) :
    (∑ z : Fin copies → H, ((groupedCopies width lane owner aligned base z).valued values).tensor x) =
      ∏ i : Fin copies, ∑ z : H, ((base z).valued values).tensor (fun p _ =>
        let a := Network.repeatLane width lane copies (i,p)
        x a.1 a.2) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact value_repeatedTags (fun i => (base (z i)).tags) values
    (Network.readExternal _ (Network.repeatLane width lane copies) x)

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPublicReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

universe u

variable {k steps exp D : ℕ} {P Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Field E] {bits : P → ℕ}
    {A : ℕ → Type u} (S : System k steps A)
    (net : ∀ n, A n → Network D (Port k P n) (width bits k n))

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance publicReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- A transition on conditioned entries and power words over the chosen
public system. The result is stored on its actual successor layout. -/
def PublicTransition (Team Param Gadget : Type) [Fintype Team] [Fintype Param] (exp : ℕ) :=
  ∀ (n : ℕ) (hn : n < steps) (c : Fin k → A n),
    (∀ i, Tracked (Port k Team n) Param Gadget exp (net n (c i))) →
    (q : (S.choose n hn c).Index) →
      Tracked (Port k Team (n+1)) Param Gadget exp (net (n+1) ((S.choose n hn c).term q))

variable (move : PublicTransition S net Team Param Gadget exp)

/-- Tag the stored output using the original dependent sequence of public
profiles. Each leaf can have independently chosen private entries. -/
noncomputable def publicReplay :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (net 0) Team Param Gadget exp n a →
      (q : (S.histories n hn a).Index) →
        Tracked (Port k Team n) Param Gadget exp (net n ((S.layer n).state ((S.histories n hn a).term q)))
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q =>
    let hj : n < steps := Nat.lt_of_succ_le hn
    let c := fun i : Fin k => (S.layer n).state ((S.histories n hj.le (a i)).term (q.1 i))
    move n hj c (fun i => publicReplay n hj.le (a i) (t i) (q.1 i)) q.2

/-- Exactness of the physical local transition after the scalar tables
have been interpreted in the chosen coefficient field. -/
def PublicTransition.Exact (values : Gadget → E) : Prop :=
  ∀ (n : ℕ) (hn : n < steps) (c : Fin k → A n)
    (tags : ∀ i, Tracked (Port k Team n) Param Gadget exp (net n (c i)))
    (x : Ports (width bits k (n+1))),
    (∏ i, ((tags i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : (S.choose n hn c).Index, ((move n hn c tags q).valued values).tensor x

set_option maxHeartbeats 1800000 in
/-- The sum on the fixed public histories is the complete product of the
interpreted leaf tensors. All histories, including zero-weight terms, occur. -/
theorem sum_publicReplay (values : Gadget → E)
    (hmove : PublicTransition.Exact S net move values) (n : ℕ) (hn : n ≤ steps)
    (a : Leaves k (A 0) n) (t : Inputs (net 0) Team Param Gadget exp n a)
    (x : Ports (width bits k n)) :
    inputValue (net 0) values n a t x =
      ∑ q, ((publicReplay S net move n hn a t q).valued values).tensor x := by
  induction n with
  | zero => exact (Fintype.sum_unique (fun _ : PUnit => (t.valued values).tensor x)).symm
  | succ n ih =>
    let hj := Nat.lt_of_succ_le hn
    let H := fun j : Fin k => S.histories n hj.le (a j)
    let st := fun j (q : (H j).Index) => (S.layer n).state ((H j).term q)
    let tag := fun j (q : (H j).Index) => publicReplay S net move n hj.le (a j) (t j) q
    change (∏ j, inputValue _ values n (a j) (t j) (fun p => x (j,p))) = _
    trans ∏ j : Fin k, ∑ q : (H j).Index, ((tag j q).valued values).tensor (fun p => x (j,p))
    · apply Finset.prod_congr rfl
      intro j _
      exact ih hj.le (a j) (t j) (fun p => x (j,p))
    rw [Fintype.prod_sum]
    change _ = ∑ q : Σ c : ∀ j, (H j).Index, (S.choose n hj (fun j => st j (c j))).Index,
      ((publicReplay S net move (n+1) hn a t q).valued values).tensor x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact hmove n hj (fun j => st j (c j)) (fun j => tag j (c j)) x

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateTranslate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- On the paper's profile encodings, the checked program equals the full signed validator. -/
theorem checkedProgram_eq (D : Directory) (k : ℕ) (h : D.ProfileWidths) :
    checkedProgram D k = D.program k := by
  rw [checkedProgram,D.clipProfiles_eq h]
  rfl

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open VPVNP.RAMTape

/-- Starting from a well-formed sparse cell packet, the actual finite translator
returns the complete requested program and retains all external wire values. -/
theorem translate_run (D : Directory) (k : ℕ) (ext : List Bool) (widths : D.ProfileWidths) :
    ∃ t ≤ translateClock D k, translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized 8 (D.program k))) := by
  let out := serialized 8 (Packet.Emit.checkedProgram D k)
  let s := io (Packet.bits D k) ext []
  have hc := Packet.Emit.compiler.ticks_cost (k,D)
  obtain ⟨t,ht,hr⟩ := PrivateProcedure.call_runs Packet.Emit.compiler IO.row hc s rfl
  have hrow : Function.update s IO.row out = io out ext [] := by
    funext p
    cases p <;> rfl
  change (PrivateProcedure.call Packet.Emit.compiler IO.row).Runs t s (Function.update s IO.row out) at hr
  rw [hrow] at hr
  obtain ⟨u,hu,hm⟩ := Fragment.moveWord_run (src:=IO.row) (dst:=IO.out) (by decide) (io out ext []) rfl
  have hout : Function.update (Function.update (io out ext []) IO.row []) IO.out out = io [] ext out := by
    funext p
    cases p <;> rfl
  change (Fragment.moveWord IO.row IO.out).Runs u (io out ext [])
    (Function.update (Function.update (io out ext []) IO.row []) IO.out out) at hm
  rw [hout] at hm
  refine ⟨t+u, ?_, ?_⟩
  · change t ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length+8*out.length+12 at ht
    change u ≤ 2*(4*out.length+3) at hu
    change t+u ≤ Packet.Emit.compiler.cost (k,D) + 8*(Packet.bits D k).length + 16*out.length + 18
    omega
  · have h := Fragment.runs_seq _ _ hr hm
    simpa only [translate,s,out,Packet.Emit.checkedProgram_eq D k widths] using h

end CellPrivate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFlatReplay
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

/-- Finiteness of the physical leaf port set at every tree height. -/
local instance flatReplayBatchFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Reorder each flat leaf's independently chosen private table into the
ordered physical tree of the geometry. -/
def flatInputs (leaf : A 0 → Network D P bits) :
    (n : ℕ) → (a : Fin (k^n) → A 0) → (∀ j, Tracked Team Param Gadget exp (leaf (a j))) →
      Inputs leaf Team Param Gadget exp n (leavesEquiv k (A 0) n a)
  | 0, _, t => t 0
  | n+1, a, t => fun i => flatInputs leaf n (fun j => a (copyIndex k n (i,j)))
      (fun j => t (copyIndex k n (i,j)))

omit [NeZero D] in
/-- The flat leaf values are precisely the independent input product. -/
theorem flat_input_value (leaf : A 0 → Network D P bits) (values : Gadget → E)
    (n : ℕ) (a : Fin (k^n) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (leaf (a j)))
    (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    inputValue leaf values n (leavesEquiv k (A 0) n a) (flatInputs leaf n a t) (nestedPorts bits k n x) =
      ∏ i, ((t i).valued values).tensor (fun p => x (i,p)) := by
  induction n with
  | zero => exact (Fintype.prod_unique (fun i : Fin 1 => ((t i).valued values).tensor (fun p => x (i,p)))).symm
  | succ n ih =>
    let f := fun i : Fin (k^(n+1)) => ((t i).valued values).tensor (fun p => x (i,p))
    have he := (copyIndex k n).prod_comp f
    rw [Fintype.prod_prod_type] at he
    refine Eq.trans ?_ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => a (copyIndex k n (i,j)))
      (fun j => t (copyIndex k n (i,j))) (fun p => x (copyIndex k n (i,p.1),p.2))

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (pos : e.Entry → Gadget)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWiredSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner k : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner (k+1) Edge)

/-- Reindex the full substituted table contraction as the exterior sum
of the products of independent, interior-summed team query batches. -/
theorem substituted_wired_queries (s : ℕ) (E : Type*) [CommRing E] (pin : Fin pins → Bool) :
    Diagonal.substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1), MvPolynomial.map (Int.castRingHom E)
        (∑ int : Edge → Bool, ∏ j : Fin r, labelQuery (Fin.last k)
          (0 : ParseTable.State (Fin (k+1) × Bool) s) (G.word pin ext int team j)) := by
  let eqv := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let value := fun links : Diagonal.Layout.Wire R r link Edge → Bool =>
    ∏ proc : Fin (R+1) × Fin r, MvPolynomial.map (Int.castRingHom E)
      (ParseTable.table _ k s (Diagonal.pairedQuery G.slot pin links proc))
  trans ∑ links, value links
  · unfold Diagonal.substituted
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro l _
    exact Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  rw [← eqv.sum_comp value, Fintype.sum_prod_type]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  simp only [map_sum,map_prod]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ints _
  dsimp only [value]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro u _
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro j _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  exact (universal_table_query k s (fun i => (G.slot (u,j) i).read pin (assignments ext ints))).trans
    (congrArg (labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s))
      (G.read_eq pin ext ints u j))

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {R r w link g D : ℕ} {P : Type}
    {N M : Network D P (fun _ => 1)} {physical : PublicPort R r w link ≃ P}

/-- Assigning the physical interval words is exactly assigning one Boolean
to each original exterior wire in the diagonal. -/
noncomputable def exteriorAssignments (R r w link g : ℕ) :
    (Exterior R r link → Bool) ≃ Ports (cableWidth (R := R) (r := r) (w := w) (link := link) (g := g)) :=
  ((cableBits R r w link g).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry fun _ _ => Bool)

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)

/-- The joined inputs, with the physical free literal and pin values, are
the actual prewired processor words at every public slot. -/
theorem physical_inputs (pin : Fin d → Bool) (ext : Exterior R r link → Bool) :
    h.bundle.joined (fun p _ => freeBits G pin p) (exteriorAssignments R r _ link g ext) =
      fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2 := by
  funext p j
  obtain ⟨s,rfl⟩ := h.bundle.ports.surjective p
  rw [Bundle.joined, Equiv.symm_apply_apply]
  let z := (Equiv.sumCongr (Equiv.refl (FreePort R r (G.program.length+t)))
    ((Equiv.refl Bool).prodCongr (cableBits R r (G.program.length+t) link g))) s
  change Bundle.slotValue _ _ s j =
    Prewire.publicBits G (physical.symm (physical (publicPortEquiv R r _ link z))).1 pin ext
      (physical.symm (physical (publicPortEquiv R r _ link z))).2
  rw [physical.symm_apply_apply, publicBits_at G pin ext z]
  cases s <;> rfl

/-- The contraction of this genuine post-sew network on the supplied
literals and pin equals the sum over the original physical exterior
variables, over any coefficient semiring. -/
theorem physical_value {S : Type*} [CommSemiring S] (T : N.Tables S) (pin : Fin d → Bool) :
    h.bundle.layout.value (h.bundle.tables T) (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, N.value T
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  rw [h.bundle.value]
  let eqv := exteriorAssignments R r (G.program.length+t) link g
  apply Fintype.sum_equiv eqv.symm
  intro y
  exact congrArg (N.value T) ((congrArg (h.bundle.joined _) (eqv.apply_symm_apply y).symm).trans
    (physical_inputs G h pin (eqv.symm y)))

/-- The same physical sum retains the unary owners and the formal
parameter and gadget factors that the cube evaluator consumes. -/
theorem physical_tracked {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool) :
    ((h.bundle.tracked t0).valued values).tensor (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) :=
  physical_value G h (t0.valued values).table pin

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFreeCanonical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM BorderVNP.Cube
open scoped Classical

variable {R r t pins link inner n w V g : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- History-independent Boolean input, with zero on unused grouped lanes. -/
noncomputable def canonicalBank (bits : Fin pins → Bool) : Ports (fun _ : FreeBlock R V => g) :=
  fillFree hg room (freeBits G bits) fun _ => false

/-- The bank used in the numbered row reads the true literal and the raw
substitution at every live input lane. -/
theorem canonical_read (bits : Fin pins → Bool) (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    canonicalBank (G := G) hg room bits a.1 a.2 = freeBits G bits z :=
  fillFree_read hg room (freeBits G bits) (fun _ => false) z

variable {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    (delivery : ReturnedDelivery G inputPin ext wire (freeDirectory R r (G.program.length+t) link V g entries desc)
      pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u)))
    (bits : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (extendGuess bits) (H u).initial)

variable {D B cn cd b ht K s : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {N : Network D P (fun _ => 1)} {physical : PublicPort R r (G.program.length+t) link ≃ P}
    (hosts : BlockHosts N physical g) (t0 : Tracked Team Param Gadget B N)
    (packet : PacketPlacement (D := D) (P := FreeBlock R V) (bits := fun _ => g) Team cn cd b ht K
      (hosts.bundle.freeGroups hosts.groupOwner))
    (pos : TableEntry cn b ht K s → Gadget)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomBundleHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellAddresses RoutingISA Diagonal.ExternalSew

/-- The six public scalar fields consumed once per original site and bottom bundle. -/
structure BundleHeader where
  /-- Absolute RAM address of the delivered opaque private metadata. -/
  siteSlot : ℕ
  /-- Number of copies represented by this one-copy private description. -/
  copies : ℕ
  /-- Cell-local bank address of the first bit in the original box. -/
  boxBase : ℕ
  /-- Distance between the starts of consecutive copies. -/
  stride : ℕ
  /-- Reserved report lanes per copy. -/
  cap : ℕ
  /-- First report lane relative to the start of a copy. -/
  orig : ℕ
  deriving DecidableEq

/-- The actual six-word row, prior to stable grouping by its final owner. -/
def BundleHeader.words (r : BundleHeader) : List ℕ :=
  [r.siteSlot,r.copies,r.boxBase,r.stride,r.cap,r.orig]

/-- The native report writer's input frame for this bundle. Only the decoded
sidecar buffer and the current output cursors are supplied by the caller. -/
def BundleHeader.writer (r : BundleHeader) (side useStart dst previousRows : ℕ) : Writer.Frame :=
  ⟨r.orig,side,r.copies,useStart,r.boxBase,r.stride,r.cap,dst,previousRows⟩

open ParseBatchSort CellAddressCircuit CellAddressPhysical CellAddressViews
variable {D s m n C d k w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M)
variable (cell : M.Site → Fin C) (aux : M.Site → ℕ)
variable (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse CellMacro FieldDirectory RoutingISA RoutingISA.CompactMachine
open scoped Classical BigOperators

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits) {F : Type*} [Fintype F]

/-- The charged clock of the actual typed private generator, decoder,
interpreter and burst load. -/
def FitsClock (D : Directory) (w n k : ℕ) (ext : List Bool) : Prop :=
  let ops := (withExternal ext (D.program k)).expand []
  2*(3*((CompactFrame.pack w (Packet.input D k ext)).length*w)+
    CompactPacket.generationCost 8 (Packet.bits D k) ext (D.program k) (CellPrivate.translateClock D k)+
    (2*(stream ops).length+1)+budget ops) ≤ n^25

/-- Actual membership of a prefixed returning choice tape in the fixed typed
cell macro, with the indicated terminal sign. -/
def Accepted {k : ℕ} (D : Directory) (w n : ℕ) (g : Fin k → Bool) (ext tail : List Bool) (sg : Bool) : Prop :=
  ((List.ofFn g).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈
    choices (CompactPacket.driver CellPrivate.translate 8 3) n (CompactFrame.pack w (Packet.input D k ext))

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomBoxLocality
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical

theorem compare_within {n wire rel : ℕ} (hw : wire < n) (hr : rel < n) :
    FactorWithin n (compareUse wire rel) := by
  simp [FactorWithin,compareUse,hw,hr]

theorem stage_within (n next : ℕ) (fs : List Factor) (room : next+count fs ≤ n)
    (fits : ∀ f ∈ fs, match f with | .unary wire _ => wire < n | _ => FactorWithin n f) :
    ∀ f ∈ stage next fs, FactorWithin n f := by
  induction fs generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hhead,htail⟩ := List.forall_mem_cons.mp fits
    cases f with
    | unary wire tag =>
      simp only [count] at room
      exact List.forall_mem_cons.mpr ⟨compare_within hhead (by omega),ih _ (by omega) htail⟩
    | truth | sign | gadget =>
      exact List.forall_mem_cons.mpr ⟨hhead,ih _ room htail⟩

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

-- OAI.Computability.BorderVNP.PackedBottomSelectedReports
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- The original relative wire selected by each listed weighted source. -/
def selectedWires : List Factor → List ℕ
  | [] => []
  | .unary wire _ :: fs => wire :: selectedWires fs
  | _ :: fs => selectedWires fs

/-- Every actual source contributes exactly one selected wire address. -/
@[simp] theorem selectedWires_length (fs : List Factor) : (selectedWires fs).length = count fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [selectedWires,count,ih]

/-- All original factors other than the weighted report comparisons succeed. -/
def ordinaryReads (bank : ℕ → Bool) (off copy : ℕ) : List Factor → Prop
  | [] => True
  | .unary _ _ :: fs => ordinaryReads bank off copy fs
  | f :: fs => (f.observe bank off copy).isSome = true ∧ ordinaryReads bank off copy fs

/-- The original-box pass fixes every private staged use to the corresponding
selected fine wire. Each unmarked factor retains its own pass condition. -/
theorem stage_pass (bank : ℕ → Bool) (off copy next : ℕ) (fs : List Factor) :
    (∀ f ∈ stage next fs, (f.observe bank off copy).isSome = true) ↔
      ordinaryReads bank off copy fs ∧ ∀ t : Fin (count fs),
        bank (off+next+t.val) = bank (off+(selectedWires fs)[t.val]'(by simp)) := by
  induction fs generalizing next with
  | nil => simp [stage,ordinaryReads,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp only [stage,List.forall_mem_cons,ordinaryReads,count,selectedWires,ih,and_assoc]
    | unary wire tag =>
      simp only [stage,List.forall_mem_cons,compareUse_observe,ih,ordinaryReads,count,selectedWires]
      constructor
      · rintro ⟨h,ho,ht⟩
        refine ⟨ho,?_⟩
        intro t
        refine Fin.cases ?_ (fun j => ?_) t
        · by_cases he : bank (off+wire) = bank (off+next)
          · simpa using he.symm
          · simp [he] at h
        · simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j
      · rintro ⟨ho,ht⟩
        have h := ht 0
        simp only [Fin.val_zero,List.getElem_cons_zero,Nat.add_zero] at h
        refine ⟨by simp [h],ho,?_⟩
        intro j
        simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ht j.succ

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomReportCursors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Exactly one equality for each element of the private weighted list. -/
@[simp] theorem links_length (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    (links base stride copies cursor ps).length = ps.length := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨p,r⟩; simp [links,ih]

/-- One owned bundle, with its true private immutable source factor list. -/
structure Bundle where
  /-- Public geometry operands read from the six-word array. -/
  header : BundleHeader
  /-- Real one-copy fine factors before staging. -/
  factors : List Factor

/-- The actual report section consumes one bit per expanded weighted source. -/
def Bundle.useBits (s : Bundle) := count s.factors * s.header.copies

/-- Supplemental records accumulated in the order of the cell's actual bottom sites. -/
def supplements : ℕ → List Bundle → List Record
  | _, [] => []
  | start, x :: xs =>
    reportRows x.header.boxBase x.header.orig x.header.cap x.header.copies start x.factors ++
      supplements (start+x.useBits) xs

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFactoryReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.FactoryReplay

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs
open scoped BigOperators Classical

variable {D exp : ℕ} {K E Team Param Gadget P Hidden : Type}
    [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P]
    {bits : P → ℕ} (F : Factory D K) {T start : ℕ} (deep : F.floor+1+F.drop*T ≤ start)

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance {n : ℕ} : Fintype (Port F.fan Team n) := Replay.batchFinite F.fan Team n

/-- Tagged output on the very same index returned by the geometric factory. -/
abbrev Emit := ∀ (t : ℕ) (ht : t < T) (child : Fin F.fan → F.State bits start t)
  (_tagged : ∀ i, Tracked (Port F.fan Team t) Param Gadget exp (child i).pack.layout)
  (j : Fin (F.output deep ht child).terms), Tracked (Port F.fan Team (t+1)) Param Gadget exp
    ((F.output deep ht child).pack j).layout

variable (emit : Emit (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (bits := bits) F deep)

def move {A : Type*} {V : A → Type*} {p q : ProfileSum A} (h : p = q)
    (terms : ∀ j : p.Index, V (p.term j)) : ∀ j : q.Index, V (q.term j) := h ▸ terms

theorem sum_move {A R : Type*} [AddCommMonoid R] {V : A → Type*} {p q : ProfileSum A}
    (h : p = q) (terms : ∀ j : p.Index, V (p.term j)) (eval : ∀ a, V a → R) :
    (∑ j, eval (q.term j) (move h terms j)) = ∑ j, eval (p.term j) (terms j) := by cases h; rfl

/-- Insert the tagged arithmetic terms at the corresponding factory node.
There are no public histories beyond the chosen terminal level. -/
noncomputable def advance : Outer.Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := exp)
    (fun _ (p : F.State bits start _) => p.pack.layout) (F.epoch deep) := by
  intro t child tagged
  let V := fun p : F.State bits start (t+1) => Tracked (Port F.fan Team (t+1)) Param Gadget exp p.pack.layout
  by_cases ht : t < T
  · exact move (V := V) (dite_eq_left ht : F.epoch deep t child = _).symm (emit t ht child tagged)
  · exact move (V := V) (dite_eq_right ht : F.epoch deep t child = _).symm (fun j : Empty => j.elim)

variable (values : Gadget → E)
    (correct : ∀ t ht child tagged x,
      (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((emit t ht child tagged j).valued values).tensor x)

variable [Fintype Hidden] (bottom : F.State bits start 0) (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

/-- The terminal tagged term before flattening, with its own private bottom assignments. -/
noncomputable def terminal (q : (F.histories deep bottom T).Index) (z : Fin (F.fan^T) → Hidden) :
    Tracked (Port F.fan Team T) Param Gadget exp ((F.histories deep bottom T).term q).pack.layout :=
  Outer.term (fun _ (p : F.State bits start _) => p.pack.layout) bottom (F.epoch deep) base
    (advance F deep emit) T z q

end Diagonal.CellEntries.FactoryReplay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM TallySidecar DiagonalTallyMaterialize
open Packing.BottomReports

/-- Addresses and fixed field dimensions supplied to the owner's traversal. -/
structure ReportLayout where
  /-- Public frame address. -/
  frame : ℕ
  /-- Frame-92 control subdirectory. -/
  control : ℕ
  /-- Beginning of the six-word owned-cell headers. -/
  headers : ℕ
  /-- Beginning of the globally grouped six-word bottom bundle headers. -/
  bundleTable : ℕ
  /-- Number of parameter coordinates before the gadget counts. -/
  parameters : ℕ
  /-- Number of possible gadget IDs, fixed with the shortening identity. -/
  gadgets : ℕ
  /-- Per-gadget count bit width. -/
  countWidth : ℕ
  /-- Scalar width of the delivered private sidecar metadata. -/
  fieldWidth : ℕ
  /-- Reserved one-copy box body length before the separate sidecar. -/
  bodyCap : ℕ
  /-- Address of the literal zero word. -/
  zeroAddr : ℕ
  /-- Tail-width output words indexed by genuine global cell. -/
  tailWidths : ℕ
  /-- Reserved supplemental checker-row arena. -/
  supplement : ℕ
  /-- Address stride of that arena between global cells. -/
  supplementStride : ℕ
  /-- Address of the two supplemental counters per global cell. -/
  counters : ℕ

/-- Persistent physical output cursors across owned cells. -/
structure ReportCursor where
  /-- First unused packed metadata word. -/
  packed : ℕ
  /-- First unused five-word descriptor position. -/
  descriptors : ℕ
  /-- First unused indirect bit-address word. -/
  refs : ℕ
  /-- Number of complete operands already emitted. -/
  prior : ℕ

/-- One immutable site description, its public clone geometry, and the prescribed
use bits of the currently considered expanded assignment. -/
structure ReportBundle where
  /-- The six public physical operands read from the retained-site traversal. -/
  header : BundleHeader
  /-- The actual original factor description in the opaque box prefix. -/
  factors : List CellSparse.Factor
  /-- Listed weighted positions, with immutable one-copy relative staging lanes. -/
  positions : List Position
  /-- One true/false choice for each listed position and each copy, in that order. -/
  uses : Fin (positions.length*header.copies) → Bool

/-- An owned cell and the reports physically guessed before its private call. -/
structure ReportCell (l : ReportLayout) where
  /-- Global cell number in the prepared owned row. -/
  number : ℕ
  /-- Absolute RAM address of the cell's supplied words. -/
  external : ℕ
  /-- Number of original supplied words before the supplement. -/
  supplied : ℕ
  /-- Number of private wires before the supplied wires in the private assignment. -/
  privateWires : ℕ
  /-- First ordinal in the stable globally grouped bottom-bundle array. -/
  first : ℕ
  /-- The cell's actual retained bottom bundles in their native order. -/
  bundles : List ReportBundle
  /-- Checked gadget fields, little-endian per coordinate. -/
  counts : Fin l.gadgets → Fin l.countWidth → Bool

/-- The owned-cell ABI contains every cell, including an empty original-bundle range. -/
def ReportCell.headerWords {l : ReportLayout} (c : ReportCell l) : List ℕ :=
  [c.number,c.external,c.supplied,c.privateWires,c.first,c.first+c.bundles.length]

/-- Number of actual weighted-use bits in this bottom bundle. -/
def ReportBundle.useCount (b : ReportBundle) := b.positions.length*b.header.copies

/-- The exact compact choice stream, with each reported bit guessed once. -/
def ReportCell.bits {l : ReportLayout} (c : ReportCell l) : List Bool :=
  (List.ofFn fun g => List.ofFn (c.counts g)).flatten ++ c.bundles.flatMap (fun b => List.ofFn b.uses)

/-- Exact count-and-use width supplied to the typed task row builder. -/
def ReportCell.tailWidth {l : ReportLayout} (c : ReportCell l) : ℕ :=
  l.gadgets*l.countWidth+(c.bundles.map ReportBundle.useCount).sum

theorem ReportCell.bits_length {l : ReportLayout} (c : ReportCell l) : c.bits.length=c.tailWidth := by
  simp [bits,tailWidth,List.length_flatten,List.map_ofFn,
    Function.comp_def,List.ofFn_const]
  rfl

/-- The per-cell count writer starts immediately after the original supplied inputs. -/
def ReportCell.countFrame {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,0,0,c.external+c.supplied,
    q.descriptors,q.refs,q.prior⟩

/-- A bundle's unary writer uses that site's decoded metadata and the current physical cursors. -/
def ReportBundle.frame (l : ReportLayout) (b : ReportBundle) (q : ReportCursor) (external : ℕ) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,b.positions.length,b.header.copies,
    external,q.descriptors,q.refs,q.prior⟩

/-- Reserve just the emitted words after the gadget block. -/
def ReportCursor.afterCounts (q : ReportCursor) (l : ReportLayout) : ReportCursor :=
  ⟨q.packed,q.descriptors+5*l.gadgets,q.refs+l.gadgets*l.countWidth,q.prior+l.gadgets⟩

/-- Reserve the count header, three fields per mark, and one operand per actual marked copy. -/
def ReportCursor.afterBundle (q : ReportCursor) (b : ReportBundle) : ReportCursor :=
  ⟨q.packed+1+3*b.positions.length,q.descriptors+5*b.useCount,q.refs+b.useCount,q.prior+b.useCount⟩

/-- The next owned cell inherits precisely the four advanced global cursors. -/
def ReportCell.after {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : ReportCursor :=
  c.bundles.foldl ReportCursor.afterBundle (q.afterCounts l)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridSeedTape
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

attribute [local instance] seedTapeDeckEq

local notation "S₀" => seedSiteCapacity n r q depth

local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation "body₀" => bodyBudget K₀

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The actual compact report suffix, immediately after the true fine and public
incoming banks of one copy. -/
noncomputable abbrev seedPositions :=
  W.sidecarPositions position code siteID edgeID portID c (3*S₀+incoming (W.seedGrouped position) c)

/-- A private literal of exactly the common published length, containing the
entire staged original box and its actual fixed-width report-position fields. -/
noncomputable def seedTape (header : ℕ) : Fin (seedDescriptionWidth n r q depth header body₀) → Bool :=
  Packet.Source.siteWithTally header body₀ (W.seedStored position code siteID edgeID portID channelID groupID c)
    (TallySidecar.bits header (W.seedPositions position code siteID edgeID portID c))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedEnrichedTotalPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Epoch Epoch.Round Cover Shortening
open scoped Classical

/-- Sum of the payload stored in all physical boxes, counted by their reduced site. -/
theorem SiteCap.sum_payload_le {D d : ℕ} {K : Type*} {P I : Type} [Fintype P] [Fintype I]
    {bits : P → ℕ} {p : Pack D P bits K} {L : ℝ} {r : SiteRoutes p I d L}
    {fields : RecordData p.layout} {B : ℕ} (h : SiteCap r fields true B) :
    ∑ v, fields.payload v ≤ CoverScale.sites I d * B := by
  have loc (tile : I → Deck (d+1)) := h tile
  exact (payload_sum_le_tiles fields.prior fields.payload (fun v => reduceMove d (r.origin v)) B
    (fun tile => (Nat.le_add_left _ _).trans (loc tile))).trans_eq
    (congrArg (· * B) (card_eq_sites I d _))

end Packing.PhysicalEpochs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing PhysicalEpochs
open PublicCapacity Diagonal TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}
variable {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (fields : RecordData bottom.val.pack.layout)

set_option maxHeartbeats 900000 in
/-- Total physical host payload on each genuine selected history. -/
theorem historyFields_total_payload_le (B : ℕ) (hbase : SiteCap bottom.val.route fields true B)
    (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    ∑ v, (M.historyFields bottom fields t q).payload v ≤
      CoverScale.sites (Cube D) (depth S start t) * (S.recordFactor^t * B) :=
  (M.historyFields_bound bottom fields true B hbase t q).sum_payload_le

/-- The selected schedule's cover and calibrated growth give a quadratic
bound for every terminal host payload together, on the same history. -/
theorem historyFields_total_payload_at_scale {a x : ℕ} (scales : EpochScales S a x)
    {n r B : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hsite : (CoverScale.sites (Cube D) start : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ))
    (small : 1+B ≤ TeamScales.width n (1/2:ℝ)) (hbase : SiteCap bottom.val.route fields true B)
    (t : ℕ) (ht : t ≤ epochs scales.τ n) (q : (packHistory bottom M.epoch t).Index) :
    ∑ v, (M.historyFields bottom fields t q).payload v ≤ (r*n+1)^2 := by
  have expo : (n:ℝ)^(9/10:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ))
      (by norm_num : (9/10:ℝ) ≤ 1)
  have hstart : CoverScale.sites (Cube D) start ≤ r*n := by
    exact_mod_cast hsite.trans (mul_le_mul_of_nonneg_left expo (Nat.cast_nonneg _))
  have tiles : CoverScale.sites (Cube D) (depth S start t) ≤ r*n :=
    (PublicCapacity.tiles_mono (Cube D) (Nat.succ_le_succ (Nat.sub_le start (S.drop*t)))).trans hstart
  have cap := (SelectedSchedule.caps_le_length S scales hn small).1 t ht
  rw [SelectedSchedule.boundary_add] at cap
  have per : S.recordFactor^t * B ≤ n := (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans cap
  have bound := (M.historyFields_total_payload_le bottom fields B hbase t q).trans (Nat.mul_le_mul tiles per)
  have rn : n ≤ r*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hr
  exact bound.trans ((Nat.mul_le_mul (Nat.le_add_right ..) (rn.trans (Nat.le_add_right ..))).trans_eq (sq _).symm)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Packing.Inherited.WorkWords
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar SelectedSchedule Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d copies : ℕ} {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring teams r time pins link inner n Edge}
variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Pins S (d+1) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool)
local notation "axes" => Fintype.card (Cube D)

local notation "degree" => Fintype.card (Direction axes)
local notation "a" => seedState S G d order position copies table words
local notation "pr" => seedBirthPrograms S order position W tag sites edges ports table words

/-- The actual persistent birth programs fit their expanded field account. A public
descriptor uses at most the full stored syntax and its private work uses at most
the expanded payload of the very same routed seed. -/
theorem seedBirthPrograms_bankCap (dB : ℕ)
    (hcap : SiteCap (a).route (seedBirthFields W position tag sites edges ports copies dB true) true
      (baseMass degree (seedBoxCapacity n r axes d degree) (seedChannelWidth n r axes d) copies dB)) :
    SiteCap (a).route (pr).bankFields true
      (baseMass degree (seedBoxCapacity n r axes d degree) (seedChannelWidth n r axes d) copies dB) := by
  let fields := seedBirthFields W position tag sites edges ports copies dB
  intro tile
  have physical := bankRecords_le (a).pack.layout pr (fields true) true
    (fun v => ⟨(pr v).program.publicNodes_le_staticNodes,Nat.le_add_right _ _⟩)
    (fun v => reduceMove (depth S (d+1) 0) ((a).route.origin v) = tile)
  exact (Nat.add_le_add_left physical 1).trans (hcap tile)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedSiteOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots

variable {R r reg w a d : ℕ}

/-- Initialize the non-startup public operand positions of every actual
processor, retaining its independently chosen program and starting state. -/
noncomputable def withOrdinary (S : SiteData R r reg 32 w a) (l : Fin (R+1) → Layout)
    (A : StartupArena) (cable plan u v gates : Fin (R+1) → ℕ) : SiteData R r reg 32 w a :=
  { S with publicWords := fun t ↦ (l t).ordinary A (cable t) (plan t) (u t) (v t) (gates t) (S.publicWords t) }

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)

local notation "mass" => initialMass (D:=D) n r d copies headerFactor

local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom

/-- Full expanded cap of the genuine seeded programs bounds the public-history
width loads, including all true copy slabs at the original tile. -/
theorem frozenLeaf_bankCap : SiteCap (a₀).route (old₀).bankFields true mass := by
  have expanded := ((plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x).choose_spec.2.1
  exact Boundary.seedBirthPrograms_bankCap S order position W tag sites edges ports table geom dB expanded

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end


