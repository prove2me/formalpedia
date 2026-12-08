-- Prove2me | Definitions.hex_00.hex_1b.Def_BorderRealization433D04
-- name    : BorderRealization433D04
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T20:30:30.358171+00:00
-- url     : https://prove2.me/theorems/001b51db-81d6-5477-8a3a-6d4a17c611d8
-- title:
--   Signed weights for the histories of a processor row
-- statement:
--   A row has a finite set of possible outcomes. The row products describe histories of these choices and the outcome values give their signed weights. Related definitions assign seed tags and numbered tally rows to the physical computation. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/RoutingISACallProduct.lean

import Mathlib
import Definitions.hex_92.hex_51.Def_BorderRealization433D03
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
-- OAI.Computability.BorderVNP.ShortenAddressReplacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)

variable {p : Pack D P bits K} (t : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (t.part a) (j a * m))

/-- Product of all physical seed networks realizes the joint wire equality
when summed over all public profile tuples. -/
theorem sum_seedNetworks (first : Fin D × Bool) (s : Ports (p.layout.cutWidths t.selected)) :
    p.layout.cutEquality t.selected s = ∑ q : ProfileCounts e j,
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)) s := by
  rw [t.equality_product]
  simp only [AddressPartition.parallel_value]
  let H := fun a => Finset.univ.image (@Profile.histogram e.count (j a))
  let val := fun a (q : ↥(H a)) =>
    (e.profile (j a) q.val).value (e.profileTables (j a) q.val first) ((b a).gather (t.inputs s a))
  have hsum (a : A) : p.layout.cutEquality (t.part a) (t.inputs s a) = ∑ q : ↥(H a), val a q := by
    rw [(b a).cutEquality_gather]
    exact (e.profile_sum (j a) first _).symm.trans (Finset.sum_coe_sort (H a) _).symm
  simp_rw [hsum, Fintype.prod_sum]
  rfl

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPowerTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}

/-- An entire packed product of scalar gadget entries has zero parameter tally. -/
theorem scalar_product_noPower {I : Type*} [Fintype I] (position : I → Gadget) :
    (counters (∏ i, gadget (Param := Param) (position i))).1 = 0 := by
  rw [counters_prod (fun i => gadget (Param := Param) (position i)) (fun _ => WithZero.coe_ne_zero)]
  simp [gadget]

/-- All three kinds of local box in a profile preserve the zero parameter
tally. The center and terminals check the shared selector, while the bank
accumulates gadget counts over the selected copies. -/
theorem profile_noPower {E : Type*} [Field E] (e : PaidIdentity E D m)
    (pos : e.Entry → Gadget) (j : ℕ) (h : Fin e.count → ℕ) (first : Fin D × Bool)
    (v : (e.profile j h).Site) (a x) :
    (counters (profileTags (Param := Param) e pos j h first v a x)).1 = 0 := by
  rcases v with ⟨⟩ | u | ⟨k,w⟩
  · exact guard_noPower _
  · exact guard_noPower _
  · exact scalar_product_noPower (I := Fin (h k)) _

namespace PowerSites

variable (sites : PowerSites Team Param Gadget b N tags)

end PowerSites

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSeedTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m b : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget Team : Type*}
    [Field E] {A : Type} [Fintype A]
variable (src : Pack D P bits (Entry Param Gadget)) (e : PaidIdentity E D m)
    (position : e.Entry → Gadget) (j : A → ℕ) (t : AddressPartition src.layout A)
    (bundle : ∀ a, Bundle src.layout (t.part a) (j a*m)) (first : Fin D × Bool)
    (q : ProfileCounts e j)

/-- Network of all selected profiles, attached to the cut in seed order. -/
noncomputable abbrev seedLayout :=
  t.parallel (fun a => (bundle a).expose (e.profile (j a) (q a).val))

/-- Each local bank reads and counts its concrete one-copy gadget positions. -/
noncomputable def seedInner :
    (seedLayout src e j t bundle q).Tables (Entry Param Gadget) :=
  t.parallelTables _ (fun a => (bundle a).exposeTables _
    (profileTags e position (j a) (q a).val first))

/-- Physical result of the simultaneous replacement, indexed directly by
the attained public histogram at each seed. -/
noncomputable def seedTags : Pack D P bits (Entry Param Gadget) :=
  let O := src.layout.cut t.selected
  let G := seedLayout src e j t bundle q
  ⟨O.sew G, O.sewTables G (src.layout.cutTables t.selected src.table)
    (seedInner src e position j t bundle first q)⟩

/-- A source's grouped unary labels survive every public histogram insertion. -/
noncomputable def seedWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (seedTags src e position j t bundle first q).layout
      (seedTags src e position j t bundle first q).table :=
  words.cutSew t.selected _ _ (fun ⟨a,v⟩ _ _ =>
    profile_noPower e position (j a) (q a).val first v _ _)

/-- For every choice of private fine variables, specialization of the true
field-valued seed identities gives an exact polynomial sum. In particular,
the weighted unary positions remain formal throughout the adaptive construction. -/
theorem sum_seedTags (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ q : ProfileCounts e j, (interpretPack values (seedTags src e position j t bundle first q)).tensor x := by
  let empty : Pack D P bits E := ⟨src.layout, fun _ _ _ => 0⟩
  let G := seedLayout src e j t bundle
  let scalar (h : ProfileCounts e j) : (G h).Tables E :=
    t.parallelTables _ (seedTables e j (p := empty) t bundle first h)
  let inner (h : ProfileCounts e j) : (G h).Tables (MvPolynomial Param E) :=
    fun v z y => C (scalar h v z y)
  have field (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality t.selected s = ∑ h, (G h).value (scalar h) s :=
    sum_seedNetworks e j (p := empty) t bundle first s
  have joint (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality (R := MvPolynomial Param E) t.selected s =
        ∑ h, (G h).value (inner h) s := by
    have eq := congrArg (C : E →+* MvPolynomial Param E) (field s)
    simpa only [Network.cutEquality, apply_ite C, map_one, map_zero, map_sum, map_prod,
      Network.value, Network.read, inner] using eq
  refine (src.layout.value_replace t.selected (interpretPack values src).table G inner joint x).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (fun tab : ((src.layout.cut t.selected).sew (G h)).Tables (MvPolynomial Param E) =>
    ((src.layout.cut t.selected).sew (G h)).value tab x)
  funext v z y
  rcases v with old | ⟨a,w⟩
  · rfl
  · exact (interpret_profileTags e position values lookup (j a) (h a).val first w _ _).symm

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateValue

open TeamPrivateTape VPVNP.RAMTape

variable {Q Γ : Type} {m g d : ℕ}

/-- Translating the finite alphabet into synchronized tracks preserves the native branch
time bound exactly. -/
theorem track_stops_iff (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ) (q : Q)
    (ts : Fin m → SymbolTape Γ) :
    Stops (trackTable a P) f q (tracks a ts) ↔ TapeStops P a.blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [Stops, TapeStops]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change Stops (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, ih]
    | two l r =>
      change Stops (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) ∧
        Stops (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, tracks_apply, ih, ih]

variable (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m) (start : Q)

theorem sweep (c : Command Q (m*g)) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (2*(m*g)+1)
      (.run (.inl (.sweep c 0 (heads t)))) (ambient t)
      (.run (.inl (.ready c.next (heads (c.apply t))))) (ambient (c.apply t)) := by
  have r := (sweep_run (trackTable a P) c t).lift Sum.inr Sum.inr_injective
    (TeamPrivateCompiler.Control.run ∘ Sum.inl) (ambient t) (target := TeamPrivateCompiler.code a digit i P start) (by
      intro q h
      change TeamPrivateFragment.rows (trackTable a P) Sum.inr TeamPrivateCompiler.Control.run TeamPrivateCompiler.Control.result (.inl q) = _
      cases hc : TeamPrivateTape.code (trackTable a P) q <;> simp_all [TeamPrivateFragment.rows])
  simpa only [install_eq, Function.comp_apply] using r

theorem cleanup (o : Option Bool) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (TeamPrivateCleanup.steps (bank t))
      (.run (.inr (o, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) (ambient t)
      (.result o) (fun _ => []) := by
  have r := TeamPrivateCleanup.all_linked (TeamPrivateCompiler.code a digit i P start) Sum.inr Sum.inr_injective
    (fun z => .run (.inr (o,z))) (.result o) (ambient t) (fun _ => rfl)
  have he : installStacks Sum.inr (ambient t) (fun _ => []) = fun _ => [] := by
    funext k; cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rwa [he] at r

end TeamPrivateValue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FinitePrivateReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue

variable {Q Γ : Type} {m g d : ℕ} {F : Type*}

/-- A deterministic segment preserves the entire leaf dictionary when its exact
elementary time is accounted for. -/
theorem leaves_segment {K S : Type} [DecidableEq K] {C : StackCode K S}
    {n q s u out} (r : StackRuns C n q s u out) (w : S → F) (ticks : ℕ) :
    FieldReplay.leaves C w (ticks+n) q s = FieldReplay.leaves C w ticks u out := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simp_all [FieldReplay.leaves]

end FieldSelect

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Prefix

/-- Replacing a guard's predicate by a pointwise equal predicate preserves its bytecode semantics. -/
theorem checks_congr {a : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (h : Checks a e p) (he : ∀ bank, p bank = q bank) : Checks a e q := fun ops f v =>
  (h ops f v).trans (by rw [he])

/-- Sequencing two compiled guard blocks conjoins the two checks. -/
theorem seq_checks {a b : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Bool}
    (ha : Checks a e p) (hb : Checks b e q) : Checks (.seq a b) e (fun bank => p bank && q bank) := by
  intro ops f v
  rw [Stmt.expand, List.append_assoc, ha, hb]
  simp [Bool.and_assoc]

open scoped Classical

/-- Initialization checks the exact initial row, with the value and sign stacks restored. -/
theorem initGen_checks (base cap : ℕ) (e : List ℕ) :
    Checks (initGen base cap) e (fun bank => decide (Initial cap fun i k => bank (address base cap i k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap 0 k) = decide (k=0))
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k = 0 <;> simp [Stmt.expand,NatExpr.eval,hk,Term.guard,
      CellMacro.value, CellMacro.Op.effect, flagTerm,Term.emit,flip,t,address,lookup]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Initial]

/-- Each generated row checks the exact prefix-count recurrence for the indicated
symbolic index and the indicated Boolean expression. -/
theorem stepGen_checks (base cap : ℕ) (i : NatExpr) (m : Term) (e : List ℕ) :
    Checks (stepGen base cap i m) e (fun bank => decide (Step cap (i.eval e) (m.eval e bank)
      fun j k => bank (address base cap j k))) := by
  let t (k : ℕ) (bank : ℕ → Bool) := decide (bank (address base cap (i.eval e + 1) k) =
    next (m.eval e bank) (fun j => bank (address base cap (i.eval e) j)) k)
  apply checks_congr (p := fun bank => (List.range (cap+1)).all (fun k => t k bank))
  · apply loop_checks
    intro k _
    unfold Checks
    intro ops f v
    by_cases hk : k=0 <;> simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, ite_true,
      ite_false, Term.value_guard, rowTest, Term.eval_equal, Term.eval, eval_flagTerm, NatExpr.eval_weaken,
      Term.eval_weaken, NatExpr.eval, List.getD_cons_zero, t, next, hk]
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [t, Step]

/-- The full generator enforces exactly the unique prefix-count flag table. -/
theorem generator_checks (base copies cap : ℕ) (matched : NatExpr → Term) (e : List ℕ)
    (m : (ℕ → Bool) → ℕ → Bool)
    (hm : ∀ bank i, (matched (.index 0)).eval (i :: e) bank = m bank i) :
    Checks (generator base copies cap matched) e (fun bank =>
      decide (Valid copies cap (m bank) fun i k => bank (address base cap i k))) := by
  apply checks_congr (seq_checks (initGen_checks base cap e)
    (loop_checks (.lit copies) _ e (fun i bank => decide (Step cap i (m bank i)
      fun j k => bank (address base cap j k))) ?_))
  · intro bank
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [Valid,NatExpr.eval]
  · intro i _
    apply checks_congr (stepGen_checks base cap (.index 0) (matched (.index 0)) (i :: e))
    intro bank
    simp [NatExpr.eval, hm]

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open scoped Classical

theorem tests_congr {s : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Prop}
    (h : Tests s e p) (he : ∀ b, p b ↔ q b) : Tests s e q :=
  checks_congr h (fun bank => by simp only [he bank])

theorem tests_term (a : Term) (e : List ℕ) (P : (ℕ → Bool) → Prop)
    (h : ∀ b, a.eval e b = true ↔ P b) : Tests a.guard e P :=
  checks_congr (term_checks a e) (fun b => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h b))

theorem tests_loop (n : ℕ) (s : Stmt) (e : List ℕ) (P : ℕ → (ℕ → Bool) → Prop)
    (h : ∀ i < n, Tests s (i::e) (P i)) :
    Tests (.loop (.lit n) s) e (fun b => ∀ i < n, P i b) :=
  checks_congr (loop_checks (.lit n) s e (fun i b => decide (P i b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,NatExpr.eval]))

theorem tests_seq {a b : Stmt} {e : List ℕ} {P Q : (ℕ → Bool) → Prop}
    (h : Tests a e P) (j : Tests b e Q) : Tests (.seq a b) e (fun v => P v ∧ Q v) :=
  checks_congr (seq_checks h j) fun v => by simp

theorem tests_list {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (P : α → (ℕ → Bool) → Prop) (h : ∀ x ∈ xs, Tests (s x) e (P x)) :
    Tests (sequence (xs.map s)) e (fun b => ∀ x ∈ xs, P x b) :=
  checks_congr (sequence_checks xs s e (fun x b => decide (P x b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,decide_eq_true_eq]))

theorem word_shift (bank : ℕ → Bool) (off : ℕ) (js : List ℕ) :
    word bank (js.map (off+·)) = word (data off bank) js := by
  induction js with
  | nil => rfl
  | cons j js ih => cases h : bank (off+j) <;> simp [word,data,ih,h]

/-- Interpreting the match predicate is equality to the true selector label. -/
theorem selectTerm_correct (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) (e : List ℕ) (b : ℕ → Bool) :
    (selectTerm off p w t i).eval e b = true ↔ label (data off b) p w (i.eval e) = t := by
  rw [selectTerm,wordIs_correct,label,← word_shift]
  simp [Port.lanes,List.map_map,Function.comp_def,portExpr,NatExpr.eval]

theorem rangeGen_checks (off copies : ℕ) (s : Port) (w terms : ℕ) (e : List ℕ) :
    Tests (rangeGen off copies s w terms) e (fun b => ∀ i < copies, label (data off b) s w i < terms) := by
  apply tests_loop
  intro i _
  apply tests_term
  intro b
  simp only [Term.eval_any, List.any_eq_true, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩, hm⟩
    have he := (selectTerm_correct ..).mp hm
    change label (data off b) s w i = t at he
    omega
  · intro h
    refine ⟨_, ⟨label (data off b) s w i,h,rfl⟩, (selectTerm_correct ..).mpr rfl⟩

theorem termGen_checks (base off copies : ℕ) (s : Port) (w t advertised : ℕ) (e : List ℕ) :
    Tests (termGen base off copies s w t advertised) e
      (fun b => CountCheck (data off b) copies s w t advertised (bankFlags b base copies)) := by
  apply tests_seq
  · apply generator_checks
    intro bank i
    apply Bool.eq_iff_iff.mpr
    rw [selectTerm_correct, selects, decide_eq_true_eq]
    rfl
  · apply tests_term
    intro b
    by_cases h : advertised ≤ copies <;> simp [h,Term.eval,flagTerm,address,bankFlags,NatExpr.eval]

theorem implies_eval (a b : Term) (e : List ℕ) (v : ℕ → Bool) :
    (a.implies b).eval e v = true ↔ (a.eval e v = true → b.eval e v = true) := by
  cases ha : a.eval e v <;> simp [Term.implies,Term.eval,ha]

theorem routeGen_checks (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) (e : List ℕ) :
    Tests (routeGen base off copies s w terms r) e
      (fun b => RouteCheck (data off b) copies s w terms (bankFlags b base copies) r) := by
  apply tests_seq
  · apply tests_term; intro b; simp [Term.eval]
  · apply tests_congr (tests_loop copies _ e (fun i b => ∀ k < copies+1, ∀ l < r.lanes,
      label (data off b) s w i = r.term → bankFlags b base copies r.term i k = true →
        data off b (r.original.atBit i l) = data off b (r.compact.atBit k l)) ?_)
    · intro b; simp only [Nat.lt_succ_iff]
    · intro i _
      apply tests_loop
      intro k _
      apply tests_loop
      intro l _
      apply tests_term
      intro b
      simp only [laneTest,implies_eval,Term.eval, Bool.and_eq_true, selectTerm_correct, Term.eval_equal,
        decide_eq_true_eq, eval_flagTerm, portExpr, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
        List.getD_cons_succ, bankFlags, data, and_imp]

/-- The compact generator checks all and only the profile constraints, including
the uniquely forced private count flags, and preserves the bank for its continuation. -/
theorem profileGen_checks (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) :
    Tests (profileGen base off copies s w hist routes) e
      (fun b => Accept (data off b) copies s w hist routes (bankFlags b base copies)) := by
  apply tests_seq (rangeGen_checks off copies s w hist.length e)
  apply tests_seq
  · apply tests_congr (tests_list hist.zipIdx (fun p => termGen base off copies s w p.2 p.1) e
      (fun p b => CountCheck (data off b) copies s w p.2 p.1 (bankFlags b base copies))
      (fun p _ => termGen_checks base off copies s w p.2 p.1 e))
    intro b
    constructor
    · intro h t
      exact h (hist[t],t.val) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    · rintro h ⟨v,i⟩ hm
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)
      change hist[i] = v at he
      change CountCheck (data off b) copies s w i v (bankFlags b base copies)
      rw [← he]
      exact h ⟨i,hi⟩
  · apply tests_list
    intro r _
    exact routeGen_checks base off copies s w hist.length r e

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalContraction
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial

open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {Param Gadget E : Type*} [CommRing E]
variable (N : Network D P bits) (cell : N.Site → Cell)

theorem sum_two {A R : Type*} [AddCommMonoid R] {l r : Fintype A} {f g : A → R}
    (h : ∀ x, f x = g x) :
    ∑ x ∈ @Finset.univ A l, f x = ∑ x ∈ @Finset.univ A r, g x :=
  Finset.sum_congr (congrArg (@Finset.univ A) (Subsingleton.elim _ _)) (fun x _ => h x)

theorem packet_explicit {I Sing : Type} [Fintype I] [Fintype Sing]
    (ww : Fintype (Sing → Bool)) (xx : Fintype (I → Ports (fun _ : Ends n => h*b)))
    (uu : Fintype (I → Selector n K h))
    (zz : ∀ u : I → Selector n K h, Fintype (∀ i, (packetNetwork D b s (u i)).Assignment))
    (yy : Fintype (I → Vertex n → Fin (h*b) → Bool))
    (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i))
    (f : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w ∈ @Finset.univ _ ww, ∑ x ∈ @Finset.univ _ xx, ∑ u ∈ @Finset.univ _ uu,
      ∑ z ∈ @Finset.univ _ (zz u), interpret values (globalEntry pos D f w x u z)) =
    ∑ w ∈ @Finset.univ _ ww, ∑ y ∈ @Finset.univ _ yy, interpret values (f w (fun i p => y i p.1)) := by
  refine Eq.trans ?_ ((packet_global_expansion pos values ht D f).trans ?_)
  · exact sum_two fun _ => sum_two fun _ => sum_two fun _ => sum_two fun _ => rfl
  · exact sum_two fun _ => sum_two fun _ => rfl

/-- Summing the actual physical paths over all local selectors recovers the
original tagged cell network as an equality of formal polynomials. -/
theorem value_eq_physical_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a : Path N cell n d blocks b h K s, interpret values (pathTag N cell slot tags x pos a) := by
  rw [← sum_common_eq_value N cell slot tags values x]
  simp only [Path, Fintype.sum_prod_type, Fintype.sum_sigma, pathTag]
  apply Finset.sum_congr rfl
  intro inside _
  exact (packet_explicit inferInstance inferInstance inferInstance (fun _ => inferInstance)
    inferInstance pos values ht (host N cell slot tags x inside)).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellReportedWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

theorem word_cons (b : ℕ → Bool) (i : ℕ) (is : List ℕ) :
    word b (i::is) = Nat.bit (b i) (word b is) := by
  cases h : b i <;> simp [word, Nat.bit, h, Nat.add_comm]

/-- A binary subtotal fits in its declared number of bits. -/
theorem word_bound (b : ℕ → Bool) (is : List ℕ) : word b is < 2 ^ is.length := by
  induction is with
  | nil => simp [word]
  | cons i is ih =>
    simp only [List.length_cons, Nat.pow_succ, word]
    split <;> omega

/-- The digit at each valid index is exactly the named bit in the original bank. -/
theorem word_digit (b : ℕ → Bool) (is : List ℕ) (i : ℕ) (h : i < is.length) :
    (word b is).testBit i = b is[i] := by
  induction is generalizing i with
  | nil => simp at h
  | cons a is ih =>
    rw [word_cons]
    cases i with
    | zero => simp
    | succ i => simpa [Nat.testBit_bit_succ] using ih i (by simpa using h)

/-- Provided the candidate fits the binary field, the checks are equivalent to
equality with the proposed subtotal. -/
theorem digitChecks_correct (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ)
    (b : ℕ → Bool) (hk : k.eval e < 2 ^ bits.length) :
    (digitChecks off bits k).eval e b = true ↔ word (data off b) bits = k.eval e := by
  simp only [digitChecks, Term.eval_all, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Term.eval_equal, Term.eval, NatExpr.eval]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits.length
    · rw [word_digit _ _ _ hi]
      exact of_decide_eq_true (h (bits[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)))
    · have hp : 2 ^ bits.length ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((word_bound ..).trans_le hp), Nat.testBit_lt_two_pow (hk.trans_le hp)]
  · intro h
    rintro ⟨a,i⟩ hm
    have hx := List.mem_zipIdx_iff_getElem?.mp hm
    have hi : i < bits.length := by
      by_contra! hg
      simp [List.getElem?_eq_none_iff.mpr hg] at hx
    have ha : bits[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hx)
    apply decide_eq_true
    change b (off+a) = (k.eval e).testBit i
    rw [← h, word_digit _ _ _ hi, ha]
    rfl

/-- The final one-hot row can contain a true bit only at the reported count. -/
theorem finishCount_checks (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) :
    Profile.Tests (finishCount base off cap bits) e (fun b =>
      ∀ k ≤ cap, b (Prefix.address base cap cap k) = true → word (data off b) bits = k) := by
  apply Prefix.checks_congr (loop_checks (.lit (cap+1)) _ e (fun k b =>
    decide (b (Prefix.address base cap cap k) = true → word (data off b) bits = k)) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, NatExpr.eval, Nat.lt_succ_iff, decide_eq_true_eq]
  · intro k hk ops st v
    have hk' : k ≤ cap := Nat.le_of_lt_succ hk
    by_cases h : k < 2 ^ bits.length
    · have hle : k - min cap (2 ^ bits.length - 1) = 0 := by omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hle, ite_true, Term.value_guard]
      have hd := digitChecks_correct off bits (.index 0) (k::e) (lookup v) h
      have he : (Term.implies (Prefix.flagTerm base cap (.lit cap) (.index 0))
            (digitChecks off bits (.index 0))).eval (k::e) (lookup v) =
          decide (lookup v (Prefix.address base cap cap k) = true → word (data off (lookup v)) bits = k) := by
        apply Bool.eq_iff_iff.mpr
        cases hb : lookup v (Prefix.address base cap cap k) <;>
          simp [Term.implies, Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval] at hb ⊢ <;>
          simp [hb, hd, NatExpr.eval]
      rw [he]
    · have hne : k - min cap (2 ^ bits.length - 1) ≠ 0 := by
        have : 0 < (2:ℕ)^bits.length := Nat.pow_pos (by decide)
        omega
      have hbad : word (data off (lookup v)) bits ≠ k := by
        have := word_bound (data off (lookup v)) bits
        omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hne, ite_false, Term.value_guard]
      simp [Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval, hbad]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileAuxRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)
open scoped Classical

/-- The loops expand to the actual nondeterministic pushes and deterministic pops. -/
theorem expand_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    (localFlags len checker).expand env =
      List.replicate len .guess ++ checker.expand env ++ CellMacro.discardBlock len := by
  simp [localFlags, Stmt.expand, NatExpr.eval, CellMacro.discardBlock,
    List.flatMap_def, List.map_const', List.append_assoc]

/-- If passing flags imply validity, and a valid data bank has exactly one
passing finite flag vector, the scoped checker is an ordinary multiplicity-one
guard. It leaves both the sign and the original wire bank intact. -/
theorem localFlags_checks (len : ℕ) (checker : Stmt) (env : List ℕ)
    (aux pass : (ℕ → Bool) → Prop) (hchecker : Profile.Tests checker env aux)
    (hsound : ∀ (v : List Bool) (x : Fin len → Bool), aux (lookup (List.ofFn x ++ v)) → pass (lookup v))
    (hunique : ∀ v : List Bool, pass (lookup v) → ∃! x : Fin len → Bool, aux (lookup (List.ofFn x ++ v))) :
    Profile.Tests (localFlags len checker) env pass := by
  intro ops f v
  obtain ⟨canonical, he⟩ : ∃ canonical : Fin len → Bool, ∀ x : Fin len → Bool,
      aux (lookup (List.ofFn x ++ v)) ↔ pass (lookup v) ∧ x = canonical := by
    by_cases h : pass (lookup v)
    · obtain ⟨c, hc, hu⟩ := hunique v h
      exact ⟨c, fun x => ⟨fun hx => ⟨h, hu x hx⟩, fun ⟨_, hx⟩ => hx.symm ▸ hc⟩⟩
    · exact ⟨fun _ => false, fun x => by simp [h, mt (hsound v x) h]⟩
  rw [expand_localFlags, CellMacro.value_uniqueBlock len canonical (pass (lookup v))]
  · by_cases h : pass (lookup v)
    · cases f
      simp [h]
    · simp [h, CellMacro.value_failed]
  · intro x tail
    simpa only [he] using hchecker tail f (List.ofFn x ++ v)

/-- Exact semantics of the scoped profile generator under arbitrary continuations. -/
theorem profileRow_checks (copies : ℕ) (selector : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (env : List ℕ) :
    Profile.Tests (profileRow copies selector w hist routes) env
      (fun bank => profileValid bank copies selector w hist routes) := by
  apply localFlags_checks _ _ _ _ _ (Profile.profileGen_checks 0 (Profile.auxSize copies hist.length) copies selector w hist routes env)
  · intro v x h
    exact ((Profile.accept_stack_iff copies selector w hist routes v x).mp h).1
  · intro v h
    let c := Profile.canonicalAux (lookup v) copies hist.length selector w
    refine ⟨c, (Profile.accept_stack_iff ..).mpr ⟨h, rfl⟩, ?_⟩
    intro x hx
    exact ((Profile.accept_stack_iff ..).mp hx).2

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)
open scoped Classical

/-- The compact count agrees with the number of rows visited by the private scan. -/
theorem Directory.visitCount_eq (D : Directory) : D.visitCount = D.occurrences.length := by
  rw [visitCount, ← D.blocks_visits, List.length_flatMap]
  simp only [BoxBlock.length_visits]

theorem foldl_checks {α : Type*} (xs : List α) (p : α → Bool) (f : Flags) :
    xs.foldl (fun s x => (⟨s.ok && p x, s.minus⟩ : Flags)) f =
      ⟨f.ok && xs.all p, f.minus⟩ := by
  induction xs generalizing f with
  | nil => simp
  | cons a xs ih => simp [ih, Bool.and_assoc]

/-- A compact box sweep checks every indexed occurrence and preserves its sign and bank. -/
theorem sweep_tests (body : FactorBody) (D : Directory) (e : List ℕ)
    (p : (ℕ → Bool) → Occurrence → ℕ → Prop)
    (h : ∀ f j off i env, Profile.Tests (body f j off i) env (fun b =>
      p b ⟨f,off.eval env,i.eval env⟩ (j.eval env))) :
    Profile.Tests (sweep body D.blocks 0) e (fun b => ∀ z ∈ D.occurrences.zipIdx, p b z.1 z.2) := by
  intro ops st v
  have hs := sweep_acts body D.blocks 0 e
    (fun b s z => (⟨s.ok && decide (p b z.1 z.2), s.minus⟩ : Flags)) h ops st v
  rw [D.blocks_visits] at hs
  rw [hs]
  simp only []
  rw [foldl_checks D.occurrences.zipIdx (fun z => decide (p (lookup v) z.1 z.2)) st]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp

/-- A range guard only removes an assignment with an actually selected out-of-range identifier. -/
theorem rangeTerm_correct (limit : ℕ) (f : Factor) (off copy : NatExpr) (e : List ℕ) (b : ℕ → Bool) :
    (rangeTerm limit off f).eval e b =
      ((f.observe b (off.eval e) (copy.eval e)).bind Prod.snd).all (fun a => decide (a < limit)) := by
  cases f with
  | gadget ws rows =>
    have he : (rowTest (tableWires off ws) (fun id => decide (limit ≤ id)) rows).eval e b =
        (rows[word b (ws.map (off.eval e + ·))]?).any (fun id => decide (limit ≤ id)) := by
      apply Bool.eq_iff_iff.mpr
      rw [rowTest_correct, tableWires_eval]
      cases rows[word b (ws.map (off.eval e + ·))]? <;> simp
    simp only [rangeTerm, Term.eval, he, Factor.observe]
    cases rows[word b (ws.map (off.eval e + ·))]? <;> simp
    rename_i a
    by_cases h : limit ≤ a <;> simp [h, show a < limit ↔ ¬ limit ≤ a by omega]
  | truth ws rows => simp [rangeTerm, Term.eval, Factor.observe]; split <;> rfl
  | sign ws rows => simp [rangeTerm, Term.eval, Factor.observe]; cases rows[word b (ws.map (off.eval e + ·))]? <;> rfl
  | unary i p => simp [rangeTerm, Term.eval, Factor.observe]; split <;> rfl

/-- Exact semantics of the range check, including missing entries. -/
theorem Directory.rangeGuard_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.rangeGuard e (fun b => ∀ o ∈ D.occurrences,
      ((o.factor.observe b o.offset o.copy).bind Prod.snd).all (fun a => decide (a < D.reportedCounts.length)) = true) := by
  apply Prefix.checks_congr (sweep_tests _ D e (fun b o _ =>
    ((o.factor.observe b o.offset o.copy).bind Prod.snd).all (fun a => decide (a < D.reportedCounts.length)) = true) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h o ho
      have hm : o ∈ D.occurrences.zipIdx.map Prod.fst := by simpa using ho
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      exact h z hz
    · intro h z hz
      have hm : z.1 ∈ D.occurrences.zipIdx.map Prod.fst := List.mem_map.mpr ⟨z,hz,rfl⟩
      exact h z.1 (by simpa using hm)
  · intro f j off copy env ops st v
    rw [Term.value_guard, rangeTerm_correct _ f off copy]
    simp

namespace Gadget

/-- The sparse traversal generates each and every transition of the rectangular count table. -/
theorem steps_checks (D : Directory) (cap aux id : ℕ) (e : List ℕ) :
    Profile.Tests (sweep (stepBody cap aux id) D.blocks 0) e (fun bank =>
      ∀ i < D.occurrences.length, Prefix.Step cap i
        ((D.occurrences[i]?).any (selected id (data aux bank)))
        (fun j k => bank (Prefix.address 0 cap j k))) := by
  apply Prefix.checks_congr (sweep_tests _ D e (fun b o idx => Prefix.Step cap idx
    (selected id (data aux b) o) (fun j k => b (Prefix.address 0 cap j k))) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h i hi
      have hm : (D.occurrences[i], i) ∈ D.occurrences.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
      simpa [List.getElem?_eq_getElem hi] using h (D.occurrences[i],i) hm
    · intro h z hz
      have he := List.mem_zipIdx_iff_getElem?.mp hz
      have hi : z.2 < D.occurrences.length := by
        by_contra! hf
        simp [List.getElem?_eq_none_iff.mpr hf] at he
      simpa [he] using h z.2 hi
  · intro f j off copy env
    apply Prefix.checks_congr (Prefix.stepGen_checks 0 cap j (factorSelect (.add (.lit aux) off) id (f.shift aux)) env)
    intro b
    rw [factorSelect_total id aux f off copy]

end Gadget
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Literal length is independent of query values and private guesses. -/
theorem payload_length (base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    (payload w base start c src).length = 6+3*k+u := by
  simp [payload,headerWords,adviceData_length]; omega

/-- Split a contiguous word array at the known first-block length. -/
theorem Words.append {m : Memory w} {start : ℕ} {xs ys : List (Word w)}
    (h : Words m start (xs++ys)) : Words m start xs ∧ Words m (start+xs.length) ys := by
  constructor
  · intro i
    exact (h ⟨i.val,by simp; omega⟩).trans (List.getElem_append_left i.isLt)
  · intro i
    have hx := h ⟨xs.length+i.val, by simp⟩
    simpa [Nat.add_assoc,List.getElem_append_right] using hx

/-- The bit packing routine reproduces the original word array. -/
theorem words_after_pack (m : Memory w) (start : ℕ) (xs : List (Word w)) :
    Words (DiagonalTallyBits.outputMemory m start (xs.map BurstRAM.wordBits)) start xs := by
  intro i
  rw [DiagonalTallyBits.outputMemory_word m start _ i.val (by simp), List.getElem_map,
    TapeWord.value_wordBits]
  exact Fin.ext (word_val w _ xs[i.val].isLt)

/-- The advised words split into a valid six-word header, the circuit's
three-word records, and the address of each public bit. -/
theorem payload_parts {m : Memory w} {base start : ℕ} {c : Circuit (Fin u ⊕ Fin v) k}
    {src : Fin u → ℕ} (h : Words m start (payload w base start c src)) :
    Words m start (headerWords w (frame base (start+6) c)) ∧ hasAdvice m base (start+6) c ∧
      (∀ i, m (start+6+3*k+i.val) = word w (src i)) := by
  obtain ⟨h₁,hs⟩ := h.append
  obtain ⟨hh,hg⟩ := h₁.append
  refine ⟨hh,hg,?_⟩
  intro i
  have h' := hs ⟨i.val, by simp⟩
  simp [headerWords,adviceData_length] at h'
  convert h' using 2; omega

/-- Reconstruct the semantic source-list contract from real memory words. -/
theorem sourcesAt_of_words (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool))
    (ha : Words m ip (xs.map (word w ∘ Prod.fst)))
    (hb : ∀ t ∈ xs, t.1 < 2^w ∧ m t.1 = wordBit w t.2) : sourcesAt m ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have h₀ := ha ⟨0,by simp⟩
    have h := hb (a,b) (by simp)
    refine ⟨by simpa using h₀,h.1,h.2,ih (ip+1) ?_ (fun t ht => hb _ (by simp [ht]))⟩
    intro i
    have h' := ha ⟨i.val+1,by simpa using i.isLt⟩
    simpa [Nat.add_assoc,Nat.add_comm 1] using h'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

theorem fitRow {f : Frame} (space : f.base + 3*f.count ≤ 2^w) {i : ℕ} (hi : i < f.count) :
    f.address i + 2 < 2^w := by unfold Frame.address; omega

theorem guard_iff {f : Frame} {i : ℕ} {s : Bank w} (ready : f.Ready i s) :
    s 6 < s 5 ↔ i < f.count := by
  change (s 6).val < (s 5).val ↔ _
  rw [ready.2.2.2.2.2.2, ready.2.2.2.2.2.1]

theorem loop_run {f : Frame} {i : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) {xs : List (Option Outcome)}
    (len : i + xs.length = f.count) (valid : f.Admitted m macros i xs) :
    ∃ t, Runs pub macros (.whileLt 6 5 body) s m (f.scanTrace m i xs) t m ∧
      f.Ready f.count t := by
  induction xs generalizing i s with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    exact ⟨s,.whileDone (fun h => (guard_iff ready).1 h |>.ne len),len ▸ ready⟩
  | cons x xs ih =>
    simp only [List.length_cons] at len
    have more : i < f.count := by omega
    obtain ⟨rowValid,tailValid⟩ := valid
    obtain ⟨gs,u,r,hu,he⟩ := row_run (pub := pub) ready (fitRow space more) more rowValid
    obtain ⟨t,tail,ht⟩ := ih hu (by omega) tailValid
    refine ⟨t,?_,ht⟩
    rw [Frame.scanTrace, ← he, List.cons_append]
    exact .whileStep ((guard_iff ready).2 more) r tail

theorem loop_decode {f : Frame} {i n : ℕ} {s : Bank w} {m : Memory w}
    (space : f.base + 3*f.count ≤ 2^w) (ready : f.Ready i s) (len : i+n=f.count)
    {es t mt} (run : Runs pub macros (.whileLt 6 5 body) s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = n ∧ f.Admitted m macros i xs ∧
      es = f.scanTrace m i xs ∧ f.Ready f.count t ∧ mt = m := by
  induction n generalizing i s es with
  | zero =>
    simp only [Nat.add_zero] at len
    obtain ⟨he,ht,hm⟩ := while_last run (fun h => (guard_iff ready).1 h |>.ne len)
    exact ⟨[],rfl,trivial,he,ht ▸ len ▸ ready,hm⟩
  | succ n ih =>
    have more : i < f.count := by omega
    obtain ⟨gs,u,mu,hs,rfl,r,tail⟩ := while_next run ((guard_iff ready).2 more)
    obtain ⟨x,hx,hu,hmu,he⟩ := row_decode ready (fitRow space more) more r
    subst mu
    obtain ⟨xs,hlen,hvalid,htail,ht,hm⟩ := ih hu (by omega) tail
    refine ⟨x::xs,by simp [hlen],⟨hx,hvalid⟩,?_,ht,hm⟩
    rw [Frame.scanTrace, ← he, ← htail, List.cons_append]

/-- The physical loop executes any admissible choice of cell macro paths, preserving
memory, and stops with its cursor at the true row count. -/
theorem directory_run {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {xs : List (Option Outcome)} (len : xs.length = (Frame.ofMemory pub m).count)
    (valid : (Frame.ofMemory pub m).Admitted m macros 0 xs) :
    ∃ t, Runs pub macros callOwnedCells s m
        (setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs) t m ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t := by
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨t,tail,ht⟩ := loop_run (pub := pub) space hu (by simpa only [Nat.zero_add] using len) valid
  exact ⟨t,start.seq tail,ht⟩

/-- Every successful native directory history decodes into one outcome per row.
A different team cannot call an unowned cell or supply guesses on its behalf. -/
theorem directory_decode {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {es t mt} (run : Runs pub macros callOwnedCells s m es t mt) :
    ∃ xs : List (Option Outcome), xs.length = (Frame.ofMemory pub m).count ∧
      (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
      es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs ∧
      (Frame.ofMemory pub m).Ready (Frame.ofMemory pub m).count t ∧ mt = m := by
  obtain ⟨_,_,_,_,rfl,first,next⟩ := seq_split run
  obtain ⟨u,start,hu⟩ := setup_run (s := s) (macros := macros) (m := m) frameFit
  obtain ⟨rfl,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
  obtain ⟨xs,len,valid,rfl,ht,hm⟩ := loop_decode space hu (Nat.zero_add _) next
  exact ⟨xs,len,valid,rfl,ht,hm⟩

/-- Native accepting traces of the compiled table correspond one-to-one to the exact
private path outcomes at its owned cells. The input choice tape, fetched addresses,
old words, signs, and chronological order are all retained by the correspondence. -/
theorem execute_directory_iff {s : Bank w} {m : Memory w}
    (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w)
    {bits es} :
    TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es.map TeamRAM.Event.choices = bits ∧ ∃! xs : List (Option Outcome),
        xs.length = (Frame.ofMemory pub m).count ∧
        (Frame.ofMemory pub m).Admitted m macros 0 xs ∧
        es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs := by
  rw [Code.execute_iff_runs (by decide : callOwnedCells.withoutAccept = true)]
  constructor
  · rintro ⟨⟨t,mt,run⟩,hb⟩
    obtain ⟨xs,len,valid,he,_,_⟩ := directory_decode frameFit space run
    refine ⟨hb,xs,⟨len,valid,he⟩,?_⟩
    rintro ys ⟨ly,vy,hy⟩
    exact Frame.scanTrace_inj _ _ _ vy valid (ly.trans len.symm)
      (List.append_cancel_left (hy.symm.trans he))
  · rintro ⟨hb,xs,⟨len,valid,rfl⟩,_⟩
    obtain ⟨t,run,_⟩ := directory_run (s := s) frameFit space len valid
    exact ⟨⟨t,m,run⟩,hb⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallProduct
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ}

/-- An optional row outcome contributes one for a skipped cell, and its returned sign otherwise. -/
def outcomeValue : Option Outcome → ℤ
  | none => 1
  | some o => o.2.value

/-- Give a list a head element while keeping both factors recoverable. -/
def prependEmb {α : Type*} : α × List α ↪ List α :=
  ⟨fun (x,xs) => x :: xs, fun ⟨_,_⟩ ⟨_,_⟩ e => Prod.ext (List.cons.inj e).1 (List.cons.inj e).2⟩

theorem prepend_apply {α : Type*} (x : α) (xs : List α) : prependEmb (x,xs) = x::xs := rfl

/-- Cartesian products of the independent, row-indexed choices. -/
def rowProducts (rows : ℕ → Finset (Option Outcome)) : ℕ → ℕ → Finset (List (Option Outcome))
  | _, 0 => {[]}
  | i, n+1 => (rows i ×ˢ rowProducts rows (i+1) n).map prependEmb

/-- Choices for this row come from the installed macro on its actual arguments. -/
def Frame.rowOptions (f : Frame) (m : Memory w) (choices : List (Word w) → Finset Outcome)
    (i : ℕ) : Finset (Option Outcome) :=
  if (m (f.address i)).val = f.team then
    if (m (f.address i+1)).val + (m (f.address i+2)).val ≤ 2^w then
      (choices (TeamRAM.previous m (f.burst m i))).map ⟨some, Option.some_injective _⟩
    else ∅
  else {none}

theorem row_mem {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i : ℕ) (x : Option Outcome) : x ∈ f.rowOptions m choices i ↔ f.Valid m macros i x := by
  unfold Frame.rowOptions Frame.Valid
  split
  · split
    · rename_i fits
      cases x <;> simp [spec,fits,eq_comm]
    · simp_all
  · simp

/-- The product enumeration gives all and only the native row outcomes for the chosen interval. -/
theorem Frame.mem_rowProducts {f : Frame} {m : Memory w} {choices : List (Word w) → Finset Outcome}
    {macros : TeamOpcode.Macros w 8} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (i n : ℕ) (xs : List (Option Outcome)) :
    xs ∈ rowProducts (f.rowOptions m choices) i n ↔ xs.length = n ∧ f.Admitted m macros i xs := by
  induction n generalizing i xs with
  | zero =>
    cases xs <;> simp [rowProducts,Admitted]
  | succ n ih =>
    cases xs <;> simp [rowProducts, prepend_apply, Finset.mem_product, row_mem spec, ih,
      Admitted, and_left_comm, and_assoc, and_comm]

/-- The sum of the products factors as the product of the row sums. -/
theorem sum_rowProducts (rows : ℕ → Finset (Option Outcome)) (i n : ℕ) :
    ∑ xs ∈ rowProducts rows i n, (xs.map outcomeValue).prod =
      ((List.range' i n).map fun j => ∑ x ∈ rows j, outcomeValue x).prod := by
  induction n generalizing i with
  | zero => simp [rowProducts]
  | succ n ih =>
    simp only [rowProducts, Finset.sum_map, prepend_apply,
      Finset.sum_product, List.map_cons, List.prod_cons, ← Finset.mul_sum, ih,
      ← Finset.sum_mul, List.range'_succ]

/-- Enumerate the actual chronological directory traces as a finite set. -/
noncomputable def Frame.histories (f : Frame) (pub : Arg → Word w) (m : Memory w)
    (choices : List (Word w) → Finset Outcome) : Finset (List (TeamRAM.Event w)) := by
  classical
  exact (rowProducts (f.rowOptions m choices) 0 f.count).image
    (fun xs => setupTrace pub m ++ f.scanTrace m 0 xs)

/-- These finite histories are precisely the accepting executions of the actual directory,
including the exact input choice tape. -/
theorem Frame.mem_histories {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (es : List (TeamRAM.Event w)) :
    es ∈ (Frame.ofMemory pub m).histories pub m choices ↔
      TeamRAM.execute (callOwnedCells.program.fetch pub macros) ⟨0,s⟩ m
        (es.map TeamRAM.Event.choices) = some es := by
  classical
  rw [histories, Finset.mem_image, execute_directory_iff frameFit room, and_iff_right rfl]
  constructor
  · rintro ⟨xs,hx,rfl⟩
    obtain ⟨len,ad⟩ := (mem_rowProducts spec ..).1 hx
    refine ⟨xs,⟨len,ad,rfl⟩,?_⟩
    rintro ys ⟨ly,ay,eq⟩
    exact scanTrace_inj _ _ _ ay ad (ly.trans len.symm) (List.append_cancel_left eq.symm)
  · rintro ⟨xs,⟨len,ad,he⟩,_⟩
    exact ⟨xs,(mem_rowProducts spec ..).2 ⟨len,ad⟩,he.symm⟩

theorem opt_prod (xs : List (Option Outcome)) :
    ((xs.filterMap id).map (TeamRAM.Sign.value ∘ Prod.snd)).prod = (xs.map outcomeValue).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [outcomeValue] at ih ⊢ <;> first | exact ih | exact Or.inl ih

/-- The sum of actual native history weights is exactly the product of the per-row
path sums, with the canonical unit value on skipped cells. -/
theorem Frame.sum_histories {pub : Arg → Word w} {f : Frame} {m : Memory w}
    {choices : List (Word w) → Finset Outcome} {macros : TeamOpcode.Macros w 8}
    (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2) :
    ∑ es ∈ f.histories pub m choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ((List.range' 0 f.count).map fun i => ∑ x ∈ f.rowOptions m choices i, outcomeValue x).prod := by
  classical
  rw [histories, Finset.sum_image]
  · simp_rw [directory_weight, opt_prod]
    exact sum_rowProducts ..
  · intro x hx y hy e
    have a := (mem_rowProducts spec ..).1 hx
    have b := (mem_rowProducts spec ..).1 hy
    exact scanTrace_inj _ _ _ a.2 b.2 (a.1.trans b.1.symm) (List.append_cancel_left e)

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

theorem setConstants_preserves {m : Memory w} {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

theorem gathered_query {m : Memory w} (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (putBits (setConstants m base) (base+2) (List.ofFn x)) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

set_option maxHeartbeats 1600000 in
/-- The deterministic native prefix constructs the entire input for the
residue evaluator from its delivered payload bits and shared source cells. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u k w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧ hasAdvice mz base (start+6) c := by
  let words := payload w base start c src
  let data := words.map BurstRAM.wordBits
  let n := 6+3*k+u
  let d := frame base (start+6) c
  have hlen : data.length = n := by simp [data,words,n,payload_length]
  have hv : gateBase base u v + k ≤ start := L.valuation
  have hp : start+n < 2^w := L.packed
  have hd : dense+n*w < 2^w := L.denseFit
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start n hframe hpub
  obtain ⟨es,z,rp,tp,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro b hb; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb; simp [BurstRAM.wordBits]) (hlen ▸ hd)
    (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let m₀ := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks n w) z m₀ :=
    ⟨es,rp,hlen ▸ tp⟩
  have packed := words_after_pack m start words
  obtain ⟨head,advised,whereAt⟩ := payload_parts (m := m₀) packed
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac z m₀ start d
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) (by dsimp [n] at hp; omega) head
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  let e := effect false q m₀ gatherSetup
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m₀ hload (by change base+1 < _; omega)
  let m₁ := setConstants m₀ base
  have gsetup : Exact pub mac gatherSetup q m₀ [] 11 e.bank m₁ := by
    have eqm : (effect false q m₀ gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m₀ gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m₀ _ from setConstants_preserves (Or.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have qs := L.sourceQuery i
      have ps := L.sourcePacked i
      have unp : m₀ (src i) = m (src i) :=
        DiagonalTallyBits.outputMemory_outside _ _ _ _ (by rw [hlen]; exact ps)
      exact ⟨L.sourceFit i, (setConstants_preserves (by omega : src i < base ∨ base+2 ≤ src i)).trans
        (unp.trans (hsrc i))⟩
  obtain ⟨last,gl,hlast⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u<_; dsimp [n] at hp; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; dsimp [n] at hp; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := L.sourceQuery i; rw [hxs]; dsimp; omega)
  have run := rt.seq (packRun.seq (rh.seq (gsetup.seq gl)))
  rw [hb] at run
  refine ⟨last,putBits m₁ (base+2) (List.ofFn x),?_,hlast.1,gathered_query base x,?_⟩
  · rw [show prepareTicks u k w = 15+(DiagonalTallyBits.ticks n w+(12+(11+(7*xs.length+1)))) by
      dsimp only [prepareTicks,n]; rw [hxs]; omega]
    exact run
  · intro i
    rw [putBits_outside _ _ _ _ (Or.inr (by simp; omega))]
    change setConstants m₀ base (start+6+i.val) = _
    rw [setConstants_preserves (Or.inr (by omega))]
    exact advised i

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMEvaluation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand storeAll storeAll_before)

variable {w : ℕ}

/-- The natural increment at one true coordinate before the common claim is read. -/
def Arena.localRow (a : Arena) (os : List Operand) (c : ℕ) : ℕ :=
  incrementAt a.frame.localBase (a.frame.localBase+c) (os.map Operand.pair)

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMAllocate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Initial scalar words supplied by the earlier packet, cell, and broadcast phases. -/
def Arena.seed {w : ℕ} (a : Arena) (pub : Arg → Word w) (m : Memory w) (p : ℕ) : Prop :=
  let d := (pub 0).val
  (m (d+33)).val=a.dim ∧ (m (d+34)).val=a.fresh ∧ (m (d+35)).val=a.count ∧
    (m (d+36)).val=a.raw ∧ (m (d+38)).val=a.teams ∧ (m (d+39)).val=a.team ∧
    (m (d+40)).val=a.width ∧ (m (d+44)).val=p ∧ (m (d+101)).val=w

variable {w : ℕ}

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalNumberedRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Tally

variable {Team Param Gadget Gadget' : Type*} {B : ℕ}

/-- Scalar positions occupy the dense table directory in their fixed order. -/
def numberScalars (t : Tally Team Param Gadget B) (scalar : Gadget ≃ Gadget') : Tally Team Param Gadget' B :=
  ⟨t.powers,fun j g => t.counts j (scalar.symm g)⟩

theorem ext_arrays (a b : Tally Team Param Gadget B) (p : a.powers=b.powers) (c : a.counts=b.counts) : a=b := by
  cases a; cases b; simp_all

end Diagonal.Tally

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} {Team Param Gadget : Type*} [Fintype Cell] [DecidableEq Cell]
    [Fintype Team] [Fintype Param]
    {N : Network D P bits} {cell : N.Site → Cell}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (words : PowerWords Team Param Gadget B N tags)
    (label : Cell → Label (n+1) d) (owner : Fin d → Team)
    (a : Path N cell n d blocks b h K s) (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

omit [Fintype Cell] in
/-- The numbered path tally reads identical local power bits and identical
scalar entries. Each lookup is recorded at its actual routed owner. -/
theorem pathTally_number :
    pathTally slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p) (words.number team param scalar)
      label (team ∘ owner) a =
    ((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar := by
  apply Tally.ext_arrays
  · rfl
  · funext t g
    let e := Equiv.subtypeEquivRight (fun v : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) =>
      show pathOwner label (team ∘ owner) a v = t ↔ pathOwner label owner a v = team.symm t from by
        cases v <;> exact team.eq_symm_apply.symm)
    simp only [pathTally,PowerWords.localTally,Tally.renumber,Tally.numberScalars]
    refine @Fintype.sum_equiv _ _ ℕ ?_ ?_ _ e _ _ ?_
    intro v
    have vals (w : N.Site ⊕ (Packet n d blocks × Vertex (n+1))) :
        w.elim (fun z => numberTables param scalar tags z (pathEdges slot a z) (fun p => x p.val))
          (pathExtra (fun p => scalar ∘ pos p) a) =
        numberEntry param scalar (w.elim (fun z => tags z (pathEdges slot a z) (fun p => x p.val)) (pathExtra pos a)) := by
      cases w with
      | inl v => rfl
      | inr pv => exact (numberEntry_gadget param scalar _).symm
    change (counters _).2 g = (counters ((e v).val.elim _ _)).2 (scalar.symm g)
    rw [vals,counters_numberEntry,Finsupp.mapDomain_equiv_apply]
    rfl

omit [Fintype Cell] in
/-- The original slot numbering and the present team assignment can differ
inside a row. Summation over all current processors recovers each numbered
exponent and each scalar multiplicity of this very same passing path. -/
theorem sum_numbered_physicalRow (j : Fin (H+U)) :
    (∑ t, physicalRow slot (numberTables param scalar tags) x (fun p => scalar ∘ pos p)
      (words.number team param scalar) label (team ∘ owner) a t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (((pathTally slot tags x pos words label owner a).renumber team param).numberScalars scalar) t j := by
  rw [sum_physicalRow,pathTally_number]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBranchDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage CellSparse

/-- The canonical binary result is the empty word exactly on equality. -/
theorem difference_bits_empty (a b : NatExpr) (env : List ℕ) :
    ((difference a b).eval env).bits = [] ↔ a.eval env = b.eval env := by
  constructor
  · intro h
    have hzero := wordValue_bits ((difference a b).eval env)
    rw [h] at hzero
    change 0 = a.eval env - b.eval env + (b.eval env - a.eval env) at hzero
    omega
  · intro h
    change (a.eval env - b.eval env + (b.eval env - a.eval env)).bits = []
    rw [h, Nat.sub_self]
    rfl

/-- The equality expression adds two layers to the larger syntax depth. -/
theorem depth_difference (a b : NatExpr) :
    Address.depth (difference a b) = max (Address.depth a) (Address.depth b) + 2 := by
  simp [difference, Address.depth, max_comm]

namespace Branch

theorem tempPorts_injective : Function.Injective tempPorts := by
  intro a b h
  cases a <;> cases b <;> simp_all [tempPorts, temp]

theorem setRow (s e o t x : List Bool) :
    Function.update (work s e o t) row x = work x e o t := by
  funext i
  rcases i with i | ⟨⟩
  · cases i <;> simp [work, row, io]
  · simp [work, row]

theorem setTemp (s e o t x : List Bool) :
    Function.update (work s e o t) temp x = work s e o x := by
  funext i
  rcases i with i | ⟨⟩ <;> simp [work, temp]

theorem mount_temp (f : Fragment IO) {n : ℕ} {i e o r e' o' : List Bool}
    (hf : f.Runs n (io i e o) (io r e' o')) (s : List Bool) :
    (f.mount tempPorts).Runs n (work s e o i) (work s e' o' r) := by
  apply f.runs_mount tempPorts_injective hf
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · rintro (k | ⟨⟩) hk
    · cases k with
      | row => rfl
      | env => exact (hk .env rfl).elim
      | out => exact (hk .out rfl).elim
    · exact (hk .row rfl).elim

theorem mount_row (f : Fragment IO) {n : ℕ} {i e o r e' o' : List Bool}
    (hf : f.Runs n (io i e o) (io r e' o')) (tmp : List Bool) :
    (f.mount (Sum.inl : IO → Ports)).Runs n (work i e o tmp) (work r e' o' tmp) := by
  apply f.runs_mount Sum.inl_injective hf
  · exact fun _ => rfl
  · exact fun _ => rfl
  · rintro (k | ⟨⟩) hk
    · exact (hk k rfl).elim
    · rfl

theorem split_work (w rest e o : List Bool) :
    ∃ t ≤ 2*(7*w.length+10), (Fragment.split row temp).Runs t
      (work (codeWord w ++ rest) e o []) (work rest e o w) := by
  obtain ⟨t, ht, hr⟩ := Fragment.split_run (src := row) (dst := temp) (by decide)
    (work (codeWord w ++ rest) e o []) w rest rfl rfl
  exact ⟨t, ht, by simpa only [setRow, setTemp] using hr⟩

theorem equal_run (child : Fragment IO) {n : ℕ} (yes no env out out' : List Bool)
    (h : child.Runs n (io yes env out) (io [] env out')) :
    ∃ t ≤ n + 2*(7*yes.length+10) + 4*no.length+2,
      (onEqual child).Runs t (work (codeWord yes ++ no) env out []) (work [] env out' []) := by
  obtain ⟨a, ha, split⟩ := split_work yes no env out
  obtain ⟨b, hb, clear⟩ := Fragment.clearStack_run row (work no env out yes)
  rw [setRow] at clear
  change b ≤ 4*no.length+2 at hb
  exact ⟨a+(b+n), by omega, Fragment.runs_seq _ _ split
    (Fragment.runs_seq _ _ clear (mount_temp child h []))⟩

theorem different_run (child : Fragment IO) {n : ℕ} (yes no val env out out' : List Bool)
    (h : child.Runs n (io no env out) (io [] env out')) :
    ∃ t ≤ n + 4*val.length + 2*(7*yes.length+10) + 4*yes.length+4,
      (onDifferent child).Runs t (work (codeWord yes ++ no) env out val) (work [] env out' []) := by
  obtain ⟨a, ha, clear₁⟩ := Fragment.clearStack_run temp (work (codeWord yes ++ no) env out val)
  rw [setTemp] at clear₁
  change a ≤ 4*val.length+2 at ha
  obtain ⟨b, hb, split⟩ := split_work yes no env out
  obtain ⟨c, hc, clear₂⟩ := Fragment.clearStack_run temp (work no env out yes)
  rw [setTemp] at clear₂
  change c ≤ 4*yes.length+2 at hc
  exact ⟨a+(b+(c+n)), by omega, Fragment.runs_seq _ _ clear₁ (Fragment.runs_seq _ _ split
    (Fragment.runs_seq _ _ clear₂ (mount_row child h [])))⟩

/-- The dispatcher evaluates the condition once and runs precisely the selected
child. Its private word is empty at both ends of the call. -/
theorem dispatch_run (evaluator child : Fragment IO) (cond yes no value env out out' : List Bool)
    {te tc : ℕ} (he : evaluator.Runs te (io cond env out) (io value env out))
    (hc : child.Runs tc (io (if value = [] then yes else no) env out) (io [] env out')) :
    ∃ t ≤ te+tc+overhead cond yes no value, (dispatch evaluator child).Runs t
      (io (branchPayload cond yes no) env out) (io [] env out') := by
  obtain ⟨a, ha, split⟩ := split_work cond (codeWord yes ++ no) env out
  have ev := mount_temp evaluator he (codeWord yes ++ no)
  let w := work (codeWord yes ++ no) env out value
  let f := Fragment.ifEmpty temp (onEqual child) (onDifferent child)
  have finish : ∃ t ≤ tc+2*(7*yes.length+10)+4*no.length+4*value.length+4*yes.length+6,
      f.Runs t w (work [] env out' []) := by
    by_cases hv : value = []
    · subst value
      obtain ⟨t, ht, hr⟩ := equal_run child yes no env out out' (by simpa using hc)
      exact ⟨t+1, by simp; omega, Fragment.ifEmpty_empty (k := temp) (by rfl) hr⟩
    · obtain ⟨t, ht, hr⟩ := different_run child yes no value env out out' (by simpa [hv] using hc)
      exact ⟨t+2, by omega, Fragment.ifEmpty_nonempty (k := temp) hv hr⟩
  obtain ⟨b, hb, ret⟩ := finish
  refine ⟨a+(te+b), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ split (Fragment.runs_seq _ _ ev ret))⟩
  unfold overhead
  omega

/-- The actual compact address encoding gives the branch semantics of
`CellSparse.Stmt.ifEq` on every lexical loop environment. -/
theorem dispatch_equalities (evaluator child : Fragment IO) (d : ℕ) (a b : NatExpr) (env : List ℕ)
    (yes no out out' : List Bool) {te tc : ℕ}
    (he : evaluator.Runs te (io (Coding.code (Address.pack d (difference a b))) (Coding.code env) out)
      (io ((difference a b).eval env).bits (Coding.code env) out))
    (hc : child.Runs tc (io (if a.eval env = b.eval env then yes else no) (Coding.code env) out)
      (io [] (Coding.code env) out')) :
    ∃ t ≤ te+tc+overhead (Coding.code (Address.pack d (difference a b))) yes no
      ((difference a b).eval env).bits, (dispatch evaluator child).Runs t
      (io (branchPayload (Coding.code (Address.pack d (difference a b))) yes no) (Coding.code env) out)
      (io [] (Coding.code env) out') := by
  apply dispatch_run _ _ _ _ _ _ _ _ _ he
  simpa only [difference_bits_empty] using hc

/-- Evaluate a bounded-depth comparison with the installed arithmetic procedure.
The sole recursive premise is the run of the selected child on its original environment. -/
theorem eval_dispatch (d : ℕ) (child : Fragment IO) (a b : NatExpr) (env : List ℕ)
    (yes no out out' : List Bool) {tc : ℕ} (hd : max (Address.depth a) (Address.depth b)+2 ≤ d)
    (hc : child.Runs tc (io (if a.eval env = b.eval env then yes else no) (Coding.code env) out)
      (io [] (Coding.code env) out')) :
    ∃ t ≤ (evalClock d).eval ((Coding.code (Address.pack d (difference a b),env)).length+1) + tc +
      overhead (Coding.code (Address.pack d (difference a b))) yes no ((difference a b).eval env).bits,
      (dispatch (eval d) child).Runs t
        (io (branchPayload (Coding.code (Address.pack d (difference a b))) yes no) (Coding.code env) out)
        (io [] (Coding.code env) out') := by
  obtain ⟨e, he, run⟩ := eval_run d (difference a b) env out (depth_difference a b ▸ hd)
  obtain ⟨t, ht, ret⟩ := dispatch_equalities (eval d) child d a b env yes no out out' run hc
  exact ⟨t, ht.trans (Nat.add_le_add_right (Nat.add_le_add_right he tc) _), ret⟩

end Branch
end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

theorem limitPorts_inj : Function.Injective limitPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [limitPorts]

/-- Starting at zero, the native ascending loop visits exactly the pure generator's
ordinal list. -/
theorem emittedRange_zero (emit : ℕ → List Bool) (n : ℕ) :
    emittedRange emit 0 n = (List.range n).flatMap emit := by
  have h (i n : ℕ) : emittedRange emit i n = (List.range' i n).flatMap emit := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [emittedRange, List.range'_succ, List.flatMap_cons, ih]
  rw [List.range_eq_range']; exact h 0 n

theorem sweep_run (child : Fragment IO) (body env out : List Bool) (emit : ℕ → List Bool)
    (cost : ℕ → ℕ) (i n : ℕ)
    (h : ∀ j, i ≤ j → j < i+n → ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ sweepCost body env cost i n,
      (Fragment.each (.inr .remaining) (iteration child)).Runs t (baseFrame body env out i n).store
        (baseFrame body env ((emittedRange emit i n).reverse ++ out) (i+n) 0).store := by
  induction n generalizing i out with
  | zero =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | succ n ih =>
    obtain ⟨d,hd,hc⟩ := h i le_rfl (by omega) out
    obtain ⟨u,hu,hr⟩ := iteration_run child body env out ((emit i).reverse ++ out) (List.replicate n true) i hc
    obtain ⟨v,hv,ht⟩ := ih ((emit i).reverse ++ out) (i+1) (fun j hj hj' => h j (by omega) (by omega))
    refine ⟨1+u+v, ?_, ?_⟩
    · rw [sweepCost]; omega
    · simp only [emittedRange, List.reverse_append, List.append_assoc, show i+(n+1) = i+1+n by omega]
      apply Fragment.each_cons (u := (baseFrame body env ((emit i).reverse ++ out) (i+1) n).store)
        (rest := List.replicate n true) (by simp [baseFrame,Frame.store,List.replicate_succ]) _ ht
      rw [Frame.update_store]
      exact hr

/-- The actual repeat instruction emits the concatenated private bytecode for all copies.
Expression time and child time refer to checked executions of the installed fragments. -/
theorem dispatch_run (evaluator child : Fragment IO) (expr body env out : List Bool)
    (n : ℕ) (emit : ℕ → List Bool) (cost : ℕ → ℕ) {e : ℕ}
    (he : evaluator.Runs e (io expr env out) (io n.bits env out))
    (hc : ∀ j < n, ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ overheadDispatch expr body n + e + sweepCost body env cost 0 n,
      (dispatch evaluator child).Runs t (io (payload expr body) env out)
        (io [] env (((List.range n).flatMap emit).reverse ++ out)) := by
  let f : Frame := {row := payload expr body,env := env,out := out}
  let f₁ : Frame := {f with row := body, limit := expr}
  let f₂ : Frame := {f₁ with limit := n.bits}
  let newOut := ((List.range n).flatMap emit).reverse ++ out
  let f₃ := baseFrame body env newOut n 0
  obtain ⟨a,ha,ra⟩ := Fragment.split_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .limit)
    (by simp) f.store expr body rfl rfl
  rw [Frame.update_store,Frame.update_store] at ra
  have rb : (evaluator.mount limitPorts).Runs e f₁.store f₂.store := by
    apply evaluator.runs_mount limitPorts_inj he
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · rintro (j|j) hj <;> cases j <;> first | rfl | exact (hj .row rfl).elim
  obtain ⟨b,hb,rc⟩ := loopBound_run (src := (Sum.inr Aux.limit : Ports)) (dst := .inr .remaining)
    (by simp) f₂.store n rfl rfl
  rw [Frame.update_store,Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := sweep_run child body env out emit cost 0 n (fun j _ hj => hc j (by omega))
  rw [emittedRange_zero, Nat.zero_add] at rd
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .index) f₃.store
  rw [Frame.update_store] at rg
  obtain ⟨k,hk,rk⟩ := Fragment.erase_run (.inl .row) (baseFrame body env newOut 0 0).store
  rw [Frame.update_store] at rk
  refine ⟨a+(e+(b+(d+(g+k)))), ?_, ?_⟩
  · change g ≤ 2*(2*n.bits.length+1) at hg
    change k ≤ 2*(2*body.length+1) at hk
    unfold overheadDispatch; omega
  · have hi : f.store = Sum.elim (io (payload expr body) env out) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    have ho : ((baseFrame body env newOut 0 0).set (.inl .row) []).store =
        Sum.elim (io [] env newOut) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    rw [hi] at ra
    rw [ho] at rk
    apply Fragment.runs_hide
    exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ rg rk))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLeafRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

theorem reverseOnto_run {K : Type} [DecidableEq K] {src dst : K} (hd : src ≠ dst)
    (s : Stacks K) :
    ∃ t ≤ 4*(s src).length+2, (reverseOnto src dst).Runs t s
      (Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_reverse hd s)
  exact ⟨t, by omega, Fragment.runs_plain hr⟩

/-- The time for a literal instruction depends only on the number of bits emitted. -/
theorem fixedLeaf_run (bits env out : List Bool) :
    ∃ t ≤ 4*bits.length+2, fixedLeaf.Runs t (io bits env out) (io [] env (bits.reverse ++ out)) := by
  obtain ⟨t, ht, hr⟩ := reverseOnto_run (src := IO.row) (dst := IO.out) (by decide) (io bits env out)
  refine ⟨t, ht, ?_⟩
  unfold fixedLeaf
  convert hr using 1
  funext j
  cases j <;> simp [io]

theorem setRow_C197 (r e o c x : List Bool) :
    Function.update (state r e o c) rowPort x = state x e o c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, rowPort]
  · simp [state, rowPort]

theorem setCount (r e o c x : List Bool) :
    Function.update (state r e o c) countPort x = state r e o x := by
  funext i
  rcases i with j | ⟨⟩ <;> simp [state, countPort]

theorem setOut (r e o c x : List Bool) :
    Function.update (state r e o c) outPort x = state r e x c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, outPort]
  · simp [state, outPort]

theorem pushOut_run (b : Bool) (r e o c : List Bool) :
    (pushOut b).Runs 1 (state r e o c) (state r e (b::o) c) := by
  have h := Routine.runs_push outPort b (state r e o c)
  rw [setOut] at h
  exact Fragment.runs_plain h

theorem readHeader_run (r e o c : List Bool) :
    readHeader.Runs 3 (state r e o c) (state r e (false::true::true::o) c) :=
  Fragment.runs_seq _ _ (pushOut_run true ..) (Fragment.runs_seq _ _ (pushOut_run true ..) (pushOut_run false ..))

theorem emitRead_run (k : ℕ) (e o : List Bool) :
    ∃ t ≤ (7*k+8)*k.bits.length+4*k+9, emitRead.Runs t (io k.bits e o)
      (io [] e ((Op.read k).bits.reverse ++ o)) := by
  obtain ⟨a, ha, hdecode⟩ := loopBound_run (src := rowPort) (dst := countPort) (by decide)
    (state k.bits e o []) k rfl rfl
  rw [setRow_C197, setCount] at hdecode
  let tag := false :: true :: true :: o
  obtain ⟨b, hb, htransfer⟩ := reverseOnto_run (src := countPort) (dst := outPort) (by decide)
    (state [] e tag (List.replicate k true))
  rw [setCount, setOut] at htransfer
  change b ≤ 4*(List.replicate k true).length+2 at hb
  rw [List.length_replicate] at hb
  change (reverseOnto countPort outPort).Runs b _ (state [] e ((List.replicate k true).reverse ++ tag) []) at htransfer
  rw [List.reverse_replicate] at htransfer
  have hlast := pushOut_run false [] e (List.replicate k true ++ tag) []
  have eqBits : false :: (List.replicate k true ++ tag) = (Op.read k).bits.reverse ++ o := by
    simp [Op.bits, tag, List.append_assoc]
  rw [eqBits] at hlast
  refine ⟨a+(3+(b+1)), by omega, Fragment.runs_hide ?_⟩
  exact Fragment.runs_seq _ _ hdecode (Fragment.runs_seq _ _ (readHeader_run ..)
    (Fragment.runs_seq _ _ htransfer hlast))

/-- An indexed read pays for evaluating the address, decoding it to unary and
emitting that many markers. Its enclosing environment is preserved. -/
theorem readLeaf_run (evaluator : Fragment IO) (payload env out : List Bool) (k : ℕ) {te : ℕ}
    (he : evaluator.Runs te (io payload env out) (io k.bits env out)) :
    ∃ t ≤ te+(7*k+8)*k.bits.length+4*k+9, (readLeaf evaluator).Runs t
      (io payload env out) (io [] env ((Op.read k).bits.reverse ++ out)) := by
  obtain ⟨b, hb, hr⟩ := emitRead_run k env out
  exact ⟨te+b, by omega, Fragment.runs_seq _ _ he hr⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLeafBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage CellSparse

/-- The selected bit is written to the output as reversed bytecode. Both expressions see
the same lexical indices and the caller's earlier output is preserved as a suffix. -/
theorem bitLeaf_run (d : ℕ) (v i : NatExpr) (env : List ℕ) (out : List Bool)
    (hv : Address.depth v ≤ d) (hi : Address.depth i ≤ d) :
    ∃ t ≤ (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1),
      (bitLeaf d).Runs t (io (Coding.code (Address.pack d v,Address.pack d i)) (Coding.code env) out)
        (io [] (Coding.code env) ((Op.literal ((v.eval env).testBit (i.eval env))).bits.reverse ++ out)) := by
  obtain ⟨t,ht,hr⟩ := pairCall_run (bitProcedure d) (Address.pack d v,Address.pack d i) env out
  dsimp only [literalWord] at hr
  rw [Address.eval_pack v env hv, Address.eval_pack i env hi] at hr
  obtain ⟨u,hu,hs⟩ := fixedLeaf_run (Op.literal ((v.eval env).testBit (i.eval env))).bits (Coding.code env) out
  refine ⟨t+u, ?_, Fragment.runs_seq _ _ hr hs⟩
  simp only [bitClock, TimeBound.eval_add, TimeBound.eval_numeral]
  change u ≤ 4*2+2 at hu
  exact Nat.add_le_add ht hu

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The certificate charge counts six header words, three words per shared gate, one
word per public query address, 81 extension words, and one bit per reference position. -/
theorem ReferencePacket.certificate_charge {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    (ReferencePacket.ofCircuit base start c src extension star).bits.length =
      w*(6+3*gates+q+81)+d := by
  rw [ReferencePacket.bits_length, ReferencePacket.offset]
  change w*((DiagonalResidueRAM.payload w base start c src).length+81)+d = _
  rw [DiagonalResidueRAM.payload_length]

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape

theorem extend_stops {Q : Type} {k : ℕ} (P : Table Q k)
    {fuel more : ℕ} {q : Q} {t : Fin k → Track} (h : TeamPrivateValue.Stops P fuel q t)
    (le : fuel ≤ more) : TeamPrivateValue.Stops P more q t ∧ paths P more q t = paths P fuel q t := by
  induction fuel generalizing more q t with
  | zero => exact h.elim
  | succ f ih =>
    cases more with
    | zero => omega
    | succ g =>
      have fg : f ≤ g := Nat.le_of_succ_le_succ le
      cases op : P q (heads t) with
      | halt a b => simp [TeamPrivateValue.Stops,paths,op]
      | one c =>
        have h' := ih (q := c.next) (t := c.apply t) (by simpa only [TeamPrivateValue.Stops,op] using h) fg
        simpa only [TeamPrivateValue.Stops,paths,op] using h'
      | two l r =>
        obtain ⟨hl,hr⟩ : TeamPrivateValue.Stops P f l.next (l.apply t) ∧ TeamPrivateValue.Stops P f r.next (r.apply t) :=
          by simpa only [TeamPrivateValue.Stops,op] using h
        obtain ⟨sl,vl⟩ := ih hl fg
        obtain ⟨sr,vr⟩ := ih hr fg
        simp only [TeamPrivateValue.Stops,paths,op,sl,sr,vl,vr,and_self]

/-- Native signed evaluation of a packed sparse descriptor. The decoder's budget
depends only on the words read from the burst. Generator work, the private reverse
sweep and the signed instruction stream are charged against the native clock. -/
theorem packed_value {w : ℕ} (generate : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {genCost : ℕ}
    (expand : generate.Runs genCost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2 * (3*((CompactFrame.pack w payload).length*w) + genCost +
      (2*(CellMacro.stream ops).length+1) + CellMacro.budget ops) ≤ n^25) :
    let table := trackTable CellDispatch.PrivateCell.alphabet (tapeTable generate)
    let startTracks := inputTracks generate (CompactFrame.pack w payload)
    TeamPrivateValue.Stops table (nativeClock n) (entry generate) startTracks ∧
      paths table (nativeClock n) (entry generate) startTracks = CellMacro.value ops ⟨true,false⟩ [] := by
  let words := CompactFrame.pack w payload
  let wire := TeamPrivateCall.inputBits words
  let prep := frontend generate
  obtain ⟨a,ha,parsed⟩ := CompactFrame.decode_packed (src := IO.env) (dst := IO.row) (by decide) hw payload
    (io [] wire []) rfl rfl
  have image : Function.update (Function.update (io [] wire []) IO.env []) IO.row payload = io payload [] [] := by
    funext i; cases i <;> simp [io]
  rw [image] at parsed
  have r := prefix_run (CompactFrame.decode IO.env IO.row) generate parsed expand
  have lim : a + (genCost + (2*(CellMacro.stream ops).length+1)) + CellMacro.budget ops ≤ stackClock n := by
    unfold stackClock
    omega
  have stack := stack_value prep wire ops r lim
  let nativeInput := input (none : Option Bool) some (tapePorts generate (.inl .env)) wire
  have bank : CellMacro.StackTape.values (tapePorts generate) nativeInput = prep.bank (io [] wire []) := by
    rw [CellMacro.StackTape.values_input]
    funext p
    cases p with
    | inl i => cases i <;> simp [Fragment.bank,io]
    | inr j => simp [Fragment.bank]
  have sim := CellMacro.StackTape.simulation (tapePorts generate) (program prep) (negative prep)
    (stackClock n) (.inl prep.body.body.entry) nativeInput
  rw [bank] at sim
  have small := (TeamPrivateValue.track_stops_iff CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).2 (sim.1.2 stack.1)
  have extend := extend_stops _ small (show 2*stackClock n ≤ nativeClock n from (Nat.mul_div_le ..).trans (Nat.le_succ _))
  exact ⟨extend.1, extend.2.trans ((track_paths CellDispatch.PrivateCell.alphabet (tapeTable generate) _ (entry generate) nativeInput).trans
      (sim.2.trans stack.2))⟩

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCellTraceCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Compact

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateValue TeamPrivateFragment
open RoutingISA RoutingISA.CompactMachine CellMacro.Generator CellMacro.StackTape

theorem leaves_lift {K L Q S : Type} {V : Type*} [DecidableEq K] [DecidableEq L]
    {c : StackCode K Q} {d : StackCode L S} (port : K → L) (hp : Function.Injective port) (label : Q → S)
    (base : Stacks L) (out : S → V) (w : Q → V)
    (hc : ∀ q, d (label q) = (c q).rename port label) (hw : ∀ q, out (label q) = w q)
    (fuel : ℕ) (q : Q) (s : Stacks K) :
    FieldReplay.leaves d out fuel (label q) (installStacks port base s) = FieldReplay.leaves c w fuel q s := by
  induction fuel generalizing q s with
  | zero => rfl
  | succ f ih =>
    rw [FieldReplay.leaves,hc,FieldReplay.leaves]
    cases c q <;> simp only [StackOp.rename,Function.comp_apply,installStacks_at hp,installStacks_update hp,ih,hw]

/-- Extending a stopping clock preserves every consumed tape and terminal output. -/
theorem stableLeaves {K Q : Type} {V : Type*} [DecidableEq K] (C : StackCode K Q)
    (w : Q → V) {small big : ℕ} {q : Q} {s : Stacks K} (halt : StopsWithin C small q s) (le : small ≤ big) :
    FieldReplay.leaves C w big q s = FieldReplay.leaves C w small q s := by
  induction small generalizing big q s with
  | zero => exact halt.elim
  | succ f ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    have fb : f ≤ b := by omega
    cases h : C q <;> simp only [StopsWithin,h] at halt <;> simp only [FieldReplay.leaves,h]
    case choose => simp only [ih halt.1 fb,ih halt.2 fb]
    all_goals exact ih halt fb

theorem stableReturn {Q Γ : Type} {V : Type*} {m : ℕ} (P : TapeTable Q Γ m) (blank : Γ)
    (w : FieldSelect.Return Q Γ V m) {small big : ℕ} {q : Q} {s : Fin m → SymbolTape Γ}
    (halt : TapeStops P blank small q s) (le : small ≤ big) (bs : List Bool) :
    FieldSelect.nativeReturn P blank w big q s bs = FieldSelect.nativeReturn P blank w small q s bs := by
  induction small generalizing big q s bs with
  | zero => exact halt.elim
  | succ f ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    have fb : f ≤ b := by omega
    cases h : P q (fun i => (s i).head) <;> simp only [TapeStops,h] at halt <;> simp only [FieldSelect.nativeReturn,h]
    case one => exact ih halt fb bs
    case two =>
      cases bs with
      | nil => rfl
      | cons bit bs => cases bit <;> first | exact ih halt.1 fb bs | exact ih halt.2 fb bs

theorem observedSign {Q : Type} {d : ℕ} (T : Table Q d) (f : ℕ) (q : Q) (t : Fin d → Track) (bs : List Bool) :
    (TeamPrivateCall.evaluate T f q t bs).bind Prod.fst =
      FieldProcessor.trackReturn T (fun _ _ neg => neg) f q t bs := by
  induction f generalizing q t bs with
  | zero => rfl
  | succ f ih =>
    cases h : T q (heads t) with
    | halt a sg => cases a <;> cases bs <;> simp [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]
    | one => simpa only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]; rfl
      | cons b bs => simp only [TeamPrivateCall.evaluate,FieldProcessor.trackReturn,h]; exact ih _ _ _

theorem returnSigns {K Q : Type} {m : ℕ} (e : K ≃ Fin m) (c : StackCode K Q)
    (neg : Q → Bool) (f : ℕ) (q : Control Q m) (t : Fin m → SymbolTape (Option Bool)) (bs : List Bool) :
    FieldSelect.nativeReturn (table e c neg) none (fun _ _ b => b) f q t bs =
      FieldSelect.nativeReturn (table e c neg) none (terminalOutput neg) f q t bs := by
  induction f generalizing q t bs with
  | zero => rfl
  | succ f ih =>
    cases h : table e c neg q (fun i => (t i).head) with
    | halt a b =>
      have eq : b = terminalOutput neg q (fun i => (t i).head) b := by
        cases q with
        | ready q => cases hc : c q <;> simp [table,hc,terminalOutput] at h ⊢; tauto
        | idle | write => simp [table] at h
      simp only [FieldSelect.nativeReturn,h,← eq]
    | one => simpa only [FieldSelect.nativeReturn,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,h]
      | cons => simp only [FieldSelect.nativeReturn,h]; exact ih _ _ _

noncomputable def signedMacro (gen : Fragment IO) :
    TeamSite.Macro (Control (Label (frontend gen)) (tapeCount gen)) (Option Bool)
      (tapeCount gen) CellDispatch.PrivateCell.symbolWidth where
  alphabet := CellDispatch.PrivateCell.alphabet
  digit := some
  inputTape := tapePorts gen (.inl IO.env)
  table := tapeTable gen
  start := entry gen

theorem choiceSign {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w))
    (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n words ↔
      FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen)))
        (nativeClock n) (entry gen) (input none some (tapePorts gen (.inl IO.env)) (TeamPrivateCall.inputBits words)) bs =
        some sg := by
  let M := signedMacro gen
  let t := input none some (tapePorts gen (.inl IO.env)) (TeamPrivateCall.inputBits words)
  rw [choices,TeamPrivateCall.mem_outcomes_iff]
  have he := FieldProcessor.trackReturn_eq M (fun _ _ b => b) (nativeClock n) (entry gen) t bs
  change FieldProcessor.trackReturn (trackTable CellDispatch.PrivateCell.alphabet (tapeTable gen))
    (fun _ _ b => b) _ _ (inputTracks gen words) bs = FieldSelect.nativeReturn (tapeTable gen) none
    (fun _ _ b => b) _ _ t bs at he
  have hs := returnSigns (tapePorts gen) (program (frontend gen)) (negative (frontend gen)) (nativeClock n) (entry gen) t bs
  change _ ↔ FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen))) _ _ t bs = _
  change FieldSelect.nativeReturn (tapeTable gen) none (fun _ _ b => b) _ _ t bs =
    FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative (frontend gen))) _ _ t bs at hs
  rw [← hs,← he,← observedSign]
  cases hx : TeamPrivateCall.evaluate _ _ _ _ _ with
  | none => simp
  | some p => rcases p with ⟨out,u⟩; cases out with
    | none => cases sg <;> simp [TeamPrivateCall.sign]
    | some b => cases b <;> cases sg <;> simp [TeamPrivateCall.sign]

/-- Membership in the real native outcome enumeration, on the compact argument
words, equals membership in the emitted interpreter's dictionary of individual
accepting tapes. No preparatory phase consumes a branch bit. -/
theorem packed_choices_iff {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (ops : List CellMacro.Op) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] []) (io [] [] (CellMacro.stream ops).reverse))
    (time : 2 * (3*((CompactFrame.pack w payload).length*w) + genCost +
      (2*(CellMacro.stream ops).length+1)+CellMacro.budget ops) ≤ n^25) (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      (bs,sg) ∈ FieldReplay.leaves CellMacro.code CellMacro.negative (CellMacro.budget ops)
        byteStart (CellMacro.bank (CellMacro.stream ops) [] []) := by
  let words := CompactFrame.pack w payload
  let wire := TeamPrivateCall.inputBits words
  let prep := frontend gen
  obtain ⟨a,ha,parsed⟩ := CompactFrame.decode_packed (src := IO.env) (dst := IO.row) (by decide) hw payload
    (io [] wire []) rfl rfl
  have image : Function.update (Function.update (io [] wire []) IO.env []) IO.row payload = io payload [] [] := by
    funext i; cases i <;> simp [io]
  rw [image] at parsed
  have pre := prefix_run (CompactFrame.decode IO.env IO.row) gen parsed compiled
  have lim : a+(genCost+(2*(CellMacro.stream ops).length+1))+CellMacro.budget ops ≤ stackClock n := by
    unfold stackClock; omega
  let t := input none some (tapePorts gen (.inl IO.env)) wire
  have bank : values (tapePorts gen) t = prep.bank (io [] wire []) := by
    rw [show t = _ from rfl,values_input]
    funext p
    cases p with
    | inl i => cases i <;> simp [Fragment.bank,io]
    | inr j => simp [Fragment.bank]
  have halt := (stack_value prep wire ops pre lim).1
  have stops := (simulation (tapePorts gen) (program prep) (negative prep) (stackClock n)
    (.inl prep.body.body.entry) t).1.2 (bank ▸ halt)
  rw [choiceSign]
  change FieldSelect.nativeReturn (tapeTable gen) none (terminalOutput (negative prep)) (nativeClock n)
    (entry gen) t bs = _ ↔ _
  have clock : 2*stackClock n ≤ nativeClock n := (Nat.mul_div_le ..).trans (Nat.le_succ _)
  change FieldSelect.nativeReturn (table (tapePorts gen) (program prep) (negative prep)) none
    (terminalOutput (negative prep)) (nativeClock n) (.ready (.inl prep.body.body.entry)) t bs = _ ↔ _
  rw [stableReturn _ _ _ stops clock,nativeReturn_iff,bank]
  let cost := a+(genCost+(2*(CellMacro.stream ops).length+1))
  let available := stackClock n - cost
  have remain : CellMacro.budget ops ≤ available := by dsimp [available,cost]; omega
  have run := TeamLink.routine_id pre (program prep) Sum.inl (.inr byteStart) (fun _ => rfl)
  change (bs,sg) ∈ FieldReplay.leaves (program prep) (negative prep) (stackClock n)
    (.inl prep.body.body.entry) (prep.bank (io [] wire [])) ↔ _
  have front := FieldSelect.leaves_segment run (negative prep) available
  change FieldReplay.leaves (program prep) (negative prep) (available+cost) (.inl prep.body.body.entry)
    (prep.bank (io [] wire [])) = FieldReplay.leaves (program prep) (negative prep) available
    (.inr byteStart) (prep.bank (io (CellMacro.stream ops) [] [])) at front
  rw [show stackClock n = available + cost by dsimp [available,cost]; omega,front]
  let store := prep.bank (io (CellMacro.stream ops) [] [])
  have hl := leaves_lift (c := CellMacro.code) (d := program prep) (bytePort prep) (OAI.Computability.BorderVNP.RoutingISA.CompactMachine.bytePort_injective prep)
    Sum.inr store (negative prep) CellMacro.negative (fun _ => rfl) (fun _ => rfl)
    available byteStart (CellMacro.bank (CellMacro.stream ops) [] [])
  rw [show installStacks (bytePort prep) store (CellMacro.bank (CellMacro.stream ops) [] []) = store
    from OAI.Computability.BorderVNP.RoutingISA.CompactMachine.installed prep _] at hl
  rw [hl,byteStart,stableLeaves _ _ (CellMacro.execute ops ⟨true,false⟩ [] _ le_rfl).1 remain]

end FiniteDiagonal.CellTrace.Compact

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

theorem allFits (l : List Term) (d : ℕ) (h : ∀ t ∈ l, t.FitsAddr d) :
    (Term.all l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons t ts ih => exact ⟨h t List.mem_cons_self, ih (fun u hu => h u (.tail _ hu))⟩

/-- Comparing the announced binary subtotal to the selected final count
uses a loop followed by one bounded conditional. -/
theorem finishCount_fitsDepth (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).FitsDepth 8 3 := by
  have hflag : (Prefix.flagTerm base cap (.lit cap) (.index 0)).FitsAddr 8 := by
    simp [Prefix.flagTerm, Term.FitsAddr, depth]
  have hbits : (digitChecks off bits (.index 0)).FitsAddr 8 := by
    apply allFits
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.equal_fitsAddr, Term.FitsAddr, depth]
  refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _,
    Term.guard_fitsDepth (Term.not _) hflag _⟩
  exact ⟨hflag,hbits⟩

/-- Each subtotal row uses the same finite-depth decoder as the original
signed and Boolean factor scans, independently of its copy count. -/
theorem Gadget.row_fitsDepth (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).FitsDepth 8 3 := by
  apply localFlags_fitsDepth _ _ _ (by decide)
  exact ⟨Prefix.initGen_fitsDepth 0 D.visitCount 8 3 (by decide) (by decide),
    Gadget.steps_fitsDepth D _ _ id, finishCount_fitsDepth 0 _ _ bits⟩

/-- Full program depth bound, covering physical wire guesses, public records,
the signed factor sweep, range tests, and every announced gadget subtotal. -/
theorem Directory.program_fitsDepth (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).FitsDepth 8 3 := by
  refine ⟨⟨by decide, by simp [depth], trivial⟩, D.recordGuards_fitsDepth,
    factorSweep_fitsDepth D 0, D.rangeGuard_fitsDepth, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_fitsDepth D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape CellSparse RationalHitting.StackLanguage

theorem set_input (r e o z : List Bool) :
    Function.update (io r e o) .row z = io z e o := by funext i; cases i <;> simp [io]

theorem zeroTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : lo.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_false (s := io (false::r) env out) rfl
  rwa [set_input]

theorem oneTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : hi.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (true::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_true (s := io (true::r) env out) rfl
  rwa [set_input]

theorem low {d h t : ℕ} {r env out emitted : List Bool}
    (hr : (leaves d).Runs t (io r env out) (io [] env emitted)) :
    (handler d h).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  cases h <;> exact zeroTag hr

theorem scan_checked {d h : ℕ} {s : Stmt} {env : List ℕ} (acc : List Bool)
    (ok : ∀ j ∈ jobs (clocks d) d s env, checked d h env j) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env),
      (generate d h).Runs t (io (serialized d s) (Coding.code env) acc)
        (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ acc)) := by
  obtain ⟨t, ht, hr⟩ := scan_run (handler d h) Job.input Job.output Job.ticks (Coding.code env)
    (jobs (clocks d) d s env) acc ok
  rw [job_inputs, job_outputs] at hr
  exact ⟨t,ht,hr⟩

theorem fixed_ok (d h : ℕ) (env : List ℕ) (o : Op) :
    checked d h env ⟨[false,false,false] ++ o.bits,o.bits,3+4*o.bits.length+2⟩ := by
  intro out
  obtain ⟨t,ht,hr⟩ := fixedLeaf_run o.bits (Coding.code env) out
  exact ⟨t+1+1+1, show t+1+1+1 ≤ 3+4*o.bits.length+2 by omega, low (zeroTag (zeroTag hr))⟩

theorem read_ok (d h : ℕ) (a : NatExpr) (env : List ℕ) (ha : Address.depth a ≤ d) :
    ∀ j ∈ jobs (clocks d) d (.read a) env, checked d h env j := by
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  intro out
  obtain ⟨e,he,run⟩ := eval_run d a env out ha
  obtain ⟨t,ht,hr⟩ := readLeaf_run (eval d) (exprBits d a) (Coding.code env) out (a.eval env) run
  refine ⟨t+1+1+1, ?_, low (zeroTag (oneTag hr))⟩
  change t+1+1+1 ≤ 3+_+(7*(a.eval env)+8)*(a.eval env).bits.length+4*(a.eval env)+9
  change e ≤ (clocks d).expr a env at he
  omega

theorem all_checked (d h : ℕ) (s : Stmt) (env : List ℕ) (hs : s.FitsDepth d h) :
    ∀ j ∈ jobs (clocks d) d s env, checked d h env j := by
  induction s generalizing h env with
  | nil => simp [jobs]
  | fixed o =>
    cases o with
    | read k => exact read_ok d h (.lit k) env (Nat.zero_le _)
    | literal b | guess | nand | guard | sign =>
      intro j hj; obtain rfl := List.mem_singleton.mp hj; exact fixed_ok d h env _
  | read a => exact read_ok d h a env hs
  | bit v i =>
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨t,ht,hr⟩ := bitLeaf_run d v i env acc hs.1 hs.2
    refine ⟨t+1+1, ?_, low (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).bit v i env
    change t ≤ (clocks d).bit v i env at ht
    omega
  | seq a b iha ihb =>
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact iha _ env hs.1 j h
    · exact ihb _ env hs.2 j h
  | loop a b ih =>
    obtain ⟨hh, ha, hb⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨e,he,evalRun⟩ := eval_run d a env acc ha
    let emit (i : ℕ) := stream (b.expand (i::env))
    let cost (i : ℕ) := scanCost (jobs (clocks d) d b (i::env))
    have child (i : ℕ) (_hi : i < a.eval env) (out : List Bool) :
        ∃ t ≤ cost i, (generate d h).Runs t (io (serialized d b) (codeWord i.bits ++ Coding.code env) out)
          (io [] (codeWord i.bits ++ Coding.code env) ((emit i).reverse ++ out)) :=
      scan_checked out (ih h (i::env) hb)
    obtain ⟨t,ht,hr⟩ := Loop.dispatch_run (eval d) (generate d h) (exprBits d a) (serialized d b)
      (Coding.code env) acc (a.eval env) emit cost evalRun child
    have hemit : (List.range (a.eval env)).flatMap emit = stream ((Stmt.loop a b).expand env) := by
      simp [Stmt.expand,emit,stream,List.flatMap_assoc]
    rw [hemit] at hr
    refine ⟨t+1+1, ?_, oneTag (zeroTag hr)⟩
    change t+1+1 ≤ 2+Loop.overheadDispatch (exprBits d a) (serialized d b) (a.eval env)+
      (clocks d).expr a env+Loop.sweepCost (serialized d b) (Coding.code env) cost 0 (a.eval env)
    change e ≤ (clocks d).expr a env at he
    omega
  | ifEq a b y n ihy ihn =>
    obtain ⟨hh, hd, hy, hn⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    let branch := Stmt.ifEq a b y n
    let answer := (stream (branch.expand env)).reverse ++ acc
    let c := if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env)
      else scanCost (jobs (clocks d) d n env)
    have choice : ∃ t ≤ c, (generate d h).Runs t
        (io (if a.eval env = b.eval env then serialized d y else serialized d n) (Coding.code env) acc)
        (io [] (Coding.code env) answer) := by
      by_cases eq : a.eval env = b.eval env
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_true] using
          scan_checked acc (ihy h env hy)
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_false] using
          scan_checked acc (ihn h env hn)
    obtain ⟨tc,htc,hc⟩ := choice
    obtain ⟨t,ht,hr⟩ := Branch.eval_dispatch d (generate d h) a b env (serialized d y)
      (serialized d n) acc answer hd hc
    refine ⟨t+1+1, ?_, oneTag (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).expr (difference a b) env+c+Branch.overhead _ _ _ _
    change t ≤ (clocks d).expr (difference a b) env+tc+Branch.overhead _ _ _ _ at ht
    dsimp only [exprBits]
    omega

/-- The actual fixed finite private generator expands every compact input satisfying its
declared syntax depths into exactly the required chronological instruction stream, within
the sum of the individual field, iteration, and command scan bounds. -/
theorem generate_run (d h : ℕ) (s : Stmt) (env : List ℕ) (out : List Bool) (hs : s.FitsDepth d h) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env), (generate d h).Runs t
      (io (serialized d s) (Coding.code env) out)
      (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ out)) :=
  scan_checked out (all_checked d h s env hs)

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISAOwnedStrictSideInverse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- The entire strict-side traversal uses only ordinary register, memory and binary-choice instructions. -/
theorem strictSide_nativeOnly (n b h K s : ℕ) : (strictSide n b h K s).nativeOnly = true := by
  have setup := (OwnedRowSetup.packet n b h K s).nativeOnly_of_unsigned (OwnedRowSetup.packet_unsigned ..)
  have vertices := (OwnedVertex.vertexRow n).nativeOnly_of_unsigned (vertexRow_frame n).1
  have swap : OwnedRowSetup.swap.nativeOnly = true := by decide
  simp only [strictSide,strictScatter,packetStage,doubleStage,Code.nativeOnly,setup,
    PacketRowData.loop_nativeOnly,singleStage_nativeOnly,swap,vertices,Bool.and_self]

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPhysicalAssignments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial BorderVNP.Cube BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 900

variable {D n d b h K s exp : ℕ} {Team Param Gadget E : Type}
    [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
    {P : Type} {bits : P → ℕ}

attribute [instance] PacketPlacement.finiteCell PacketPlacement.decCell

namespace PacketPlacement

variable {N : Network D P bits} (packet : PacketPlacement Team n d b h K N)
    (t : Tracked Team Param Gadget exp N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget)

/-- Exactly the exponents and selected table multiplicities read on this path. -/
noncomputable def tally (a : packet.Passing t x pos) : Tally Team Param Gadget exp :=
  pathTally packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team a.val.2.2.2.1) a.val

/-- Conditional on the public history and private bottom choices, the final
network value is the sum of the monomials read on its passing cube paths. -/
theorem value_eq_passing (values : Gadget → E) (valid : ValidTables (values ∘ pos)) :
    (t.valued values).tensor x =
      ∑ a : packet.Passing t x pos, monomial (packet.tally t x pos a).exponents
        ((packet.tally t x pos a).coefficient values) := by
  let tag := pathTag N packet.cell packet.slot t.tags x (fun _ => pos)
  refine (value_eq_physical_paths N packet.cell packet.slot t.tags x (fun _ => pos) values
    (fun _ => valid)).trans ?_
  trans ∑ a ∈ Finset.univ.filter (fun a => tag a ≠ 0), interpret values (tag a)
  · apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro a _ ha
    have hz : tag a = 0 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    change interpret values (tag a) = 0
    rw [hz, map_zero]
  rw [Finset.sum_subtype (p := fun a => tag a ≠ 0) (Finset.univ.filter (fun a => tag a ≠ 0))
    (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  exact Finset.sum_congr rfl fun a _ => interpret_path_tally packet.slot t.tags x (fun _ => pos)
    t.words packet.label (packet.team a.val.2.2.2.1) values a.val a.property

end PacketPlacement

namespace Assigned

variable {History Hidden Pin : Type} [Fintype History] [Fintype Hidden]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team Param Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)

/-- Read this actual row's term, still on the original parameter names. -/
noncomputable def term (i : Pin) (a : Path N packet tags pin pos i) : Tally Team Param Gadget exp :=
  (packet a.1).tally (tags a.1 a.2.1) (pin i a.1) pos a.2.2

/-- Actual terminal layouts, hidden choices and all passing bits form the
single finite path sum needed by the coefficient reader. -/
theorem sum_terms (values : Gadget → E) (valid : ValidTables (values ∘ pos)) (i : Pin) :
    (∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) =
      ∑ a : Path N packet tags pin pos i, monomial (term N packet tags pin pos i a).exponents
        ((term N packet tags pin pos i a).coefficient values) := by
  let (q : History) (z : Hidden) : Fintype ((packet q).Passing (tags q z) (pin i q) pos) :=
    (packet q).passingFintype (tags q z) (pin i q) pos
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun z _ => (packet q).value_eq_passing (tags q z) (pin i q) pos values valid

end Assigned
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAssignedRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Assigned

open Crossing MvPolynomial ParseTable BorderVNP.Cube
open scoped Classical BigOperators

variable {D n d b h K s exp k size : ℕ}
    {Team Team' Gadget E History Hidden Pin PhysicalPin Wire Proc : Type}
    [Fintype Team] [Fintype Team'] [Fintype Gadget] [Field E]
    [Fintype History] [Fintype Hidden] [Fintype Wire] [Fintype Proc]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Team')

/-- The exponent and scalar multiplicity arrays of the numbered arithmetic
branch for this particular passing physical assignment. -/
noncomputable def numbered (i : Pin) (a : Path N packet tags pin pos i) :=
  (term N packet tags pin pos i a).renumber teams (numberedLabelEquiv ord k size)

/-- Substitute the exterior-sewn compression expansion into the numbered
parse row. The summation uses the actual accepting bit assignments, with
independent private bottom choices and all packet coordinates. -/
theorem numbered_row (layout : Proc → Fin (k+1) → InputSlot PhysicalPin Wire)
    (encode : Pin → PhysicalPin → Bool) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (i : Pin) (sewn : substituted E k size layout (encode i) =
      ∑ q, ∑ z, ((tags q z).valued values).tensor (pin i q)) :
    numberedSubstituted E k size ord layout (encode i) =
      ∑ a : Path N packet tags pin pos i, monomial
        (numbered N packet tags pin pos ord teams i a).exponents
        ((numbered N packet tags pin pos ord teams i a).coefficient values) :=
  numbered_tally_expansion k size ord teams layout (encode i) values (term N packet tags pin pos i)
    (sewn.trans (sum_terms N packet tags pin pos values valid i))

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped BigOperators Classical

set_option synthInstance.maxSize 1000

variable {n d blocks b h K s D B : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    [Fintype Cell] [DecidableEq Cell] {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {N : Network D P bits} {cell : N.Site → Cell}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (words : PowerWords Team Param Gadget B N tags) (label : Cell → Label (n+1) d)
    (team : Fin d → Team)

omit [Fintype Cell] [DecidableEq Cell] [Fintype Param] in
/-- On any actual path, a cube vertex selects exactly one local table
position. The public owner of this vertex can depend on the entire selector. -/
theorem pathExtra_count_le_one (a : Path N cell n d blocks b h K s)
    (v : Packet n d blocks × Vertex (n+1)) (g : Gadget) :
    (counters (pathExtra (Param := Param) pos a v)).2 g ≤ 1 := by
  let selected := pos v.1 (Cube.Tally.packetEntry D b s (a.2.2.2.1 v.1) v.2 (a.2.2.1 v.1) (a.2.2.2.2 v.1))
  change (Finsupp.single selected (1:ℕ)) g ≤ 1
  classical
  by_cases h : selected = g <;> simp [h]

omit [Fintype Cell] in
/-- Every global scalar multiplicity fits the total expanded host payload
plus one table use for each packet vertex, independent of owner and field. -/
theorem pathTally_count_le {payload : N.Site → ℕ} (ht : PayloadBound tags payload)
    (a : Path N cell n d blocks b h K s) (g : Gadget) :
    (∑ t, (pathTally slot tags x pos words label team a).counts t g) ≤
      (∑ v, payload v) + Fintype.card (Packet n d blocks × Vertex (n+1)) :=
  words.counts_le_payload (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a)
    (pathOwner label team a) ht (pathExtra_count_le_one pos a) g

end Cube.Physical

namespace Diagonal.Tally

open scoped BigOperators Classical

/-- Numbering teams and parameter labels for the entry reader preserves each
scalar's exact total multiplicity. -/
theorem sum_renumber_counts {T U P Q G : Type*} [Fintype T] [Fintype U]
    {b : ℕ} (teams : T ≃ U) (params : P ≃ Q) (t : Tally T P G b) (g : G) :
    (∑ u, (t.renumber teams params).counts u g) = ∑ v, t.counts v g :=
  Fintype.sum_equiv teams.symm _ _ (fun _ => rfl)

end Diagonal.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSpecializedFlatReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay
open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D : ℕ} {P Team Param Gadget E : Type}
  [Fintype Team] [Fintype Param] [Field E] {bits : P → ℕ} {A : ℕ → Type u}

/-- Finiteness of the flat replay input ports, independent of the scalar field. -/
local instance specializedFlatBatchFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Flatten the ports of a network independently of any scalar table. -/
abbrev flatLayout (n : ℕ) (M : Network D (Port k P n) (width bits k n)) :=
  (flattenPack n (⟨M, fun _ _ _ => ()⟩ : Pack D _ _ Unit)).layout

variable (S : System k steps A) (net : ∀ n, A n → Network D (Port k P n) (width bits k n))
  (move : PublicTransition S net Team Param Gadget exp)

/-- Flatten a prescribed public system's actual stored terminal layout, preserving
the exact row-major leaf label on every unary power word. -/
noncomputable def publicFlat (n : ℕ) (hn : n ≤ steps) (a : Fin (k ^ n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (net 0 (a j)))
    (q : (S.histories n hn (leavesEquiv k _ n a)).Index) :
    Tracked (Fin (k ^ n) × Team) Param Gadget exp
      (flatLayout n (net n ((S.layer n).state ((S.histories n hn (leavesEquiv k _ n a)).term q)))) := by
  let s := publicReplay S net move n hn _ (flatInputs _ n a t) q
  exact ⟨s.flat.tags, s.flat.words.relabel (portEquiv k Team n).symm⟩

/-- The physical stored flat terminals of any exact public transition give the
full input product, even when the public choices and scalar evaluation live
over different fields. -/
theorem publicFlat_sum (values : Gadget → E) (exactMove : PublicTransition.Exact S net move values)
    (n : ℕ) (hn : n ≤ steps) (a : Fin (k ^ n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (net 0 (a j)))
    (x : Ports (fun q : Fin (k ^ n) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((publicFlat S net move n hn a t q).valued values).tensor x := by
  exact (flat_input_value (net 0) values n a t x).symm.trans
    (sum_publicReplay S net move values exactMove n hn _ (flatInputs _ n a t) (nestedPorts bits k n x))

variable {m : ℕ} [NeZero D] {I K : Type} [Fintype I] [Field K]
  {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
  {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFreePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction ParseBatch
open scoped Classical BigOperators

variable {R r w link V g D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- The fully sewn and grouped network retains every tracked use bit and tag. -/
noncomputable def BlockHosts.grouped {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {b : ℕ} (t : Tracked Team Param Gadget b N) :=
  (h.bundle.tracked t).packExternal (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner (h.groupAligned hg room)

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- Whatever bits the receiver stores in exterior gaps or padding, the contraction
reads exactly its actual free-field deliveries and sums over all real exterior wire
assignments. No branch depends on the contents of an unused lane. -/
theorem physical_grouped {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [CommSemiring E]
    {b : ℕ} (t0 : Tracked Team Param Gadget b N) (values : Gadget → E) (pin : Fin d → Bool)
    (bank : Ports (fun _ : FreeBlock R V => g))
    (delivered : ∀ p, bank (freeLane hg room p).1 (freeLane hg room p).2 = freeBits G pin p) :
    ((h.grouped hg room t0).valued values).tensor bank =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (fun p _ => Prewire.publicBits G (physical.symm p).1 pin ext (physical.symm p).2) := by
  have eq : Network.readExternal _ (freeLane hg room) bank = fun p _ => freeBits G pin p :=
    funext fun p => funext fun _ => delivered p
  have val := h.bundle.layout.value_packExternal (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) ((h.bundle.tracked t0).valued values).table bank
  rw [eq] at val
  exact val.trans (physical_tracked G h t0 values pin)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBottomSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r pins link n D q depth t inner g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The field-polynomial value of these transported public tables. -/
theorem seed_read {E : Type*} [CommRing E] (values : Gadget → E)
    (x : Fin r × Fin (publicWidth G) → Bool) :
    (∑ z : W.Hidden position, ((W.seed position z).valued values).tensor (fun p _ => x p)) =
      MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
        ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) x int (j,l))) := by
  refine (Finset.sum_congr (Finset.ext fun _ => by simp) fun z _ => ?_).trans (W.seed_value position values x)
  exact Tracked.castLayout_tensor (W.seedGrid_eq position) ⟨W.seedTags position z,W.seedWords position z⟩ values _

/-- The fields of all original processors, read back from the actual grouped
addresses. Private fine assignments vary independently across copies. -/
theorem bundle_read {E : Type*} [CommRing E] (values : Gadget → E) (copies : ℕ)
    (x : Ports (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) =>
      copies*blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))))
    (fields : Fin copies → Fin r × Fin (publicWidth G) → Bool)
    (reads : ∀ i p, let a := Network.repeatLane (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) =>
      blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) (wiredLane G _ Fintype.card_pos) copies (i,p)
      x a.1 a.2 = fields i p) :
    (∑ z : Fin copies → W.Hidden position, ((W.bundle position copies z).valued values).tensor x) =
      ∏ i, MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
        ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) (fields i) int (j,l))) := by
  refine (Tracked.sum_groupedCopies _ (wiredLane G _ Fintype.card_pos) order
    (wired_aligned G q depth order position) (W.seed position) values x).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  refine Eq.trans ?_ (W.seed_read position values (fields i))
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg ((W.seed position z).valued values).tensor
  funext p _
  exact reads i p

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedReportWriterDecoded
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord TallySidecar DiagonalTallyBits

theorem decoded_field {w : ℕ} (m : Memory w) (d H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (j : ℕ) (hj : j < (fields ps).length) :
    (outputMemory m d (words H ps) (d+j)).val = (fields ps)[j] := by
  have hi : j < (words H ps).length := by simpa [words] using hj
  have hs : (words H ps)[j].length ≤ w := by simpa [words] using hw
  rw [outputMemory_word_val _ _ _ j hi hs]
  have he := congrArg (fun (xs : List ℕ) => xs[j]?) (words_values H ps valid)
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.map_some,Option.some.injEq] using he

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomReportFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

set_option maxRecDepth 12000

/-- Supplemental rows are exactly wiring tests, with no new table traversal. -/
def Wiring : Record → Prop
  | .zero .. | .equal .. => True
  | _ => False

theorem links_wiring (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    ∀ r ∈ links base stride copies cursor ps, Wiring r := by
  induction ps generalizing cursor with
  | nil => simp [links]
  | cons a ps ih =>
    rcases a with ⟨p,rel⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · trivial
    · exact ih _ r hr

/-- Only equality and zero rows appear in the final appended list. -/
theorem supplements_wiring (start : ℕ) (bs : List Bundle) : ∀ r ∈ supplements start bs, Wiring r := by
  induction bs generalizing start with
  | nil => simp [supplements]
  | cons x bs ih =>
    intro r hr
    rcases List.mem_append.mp hr with hx | ht
    · rcases List.mem_append.mp hx with hl | hz
      · exact links_wiring _ _ _ _ _ r hl
      · rw [List.mem_singleton] at hz
        subst r
        trivial
    · exact ih _ r ht

theorem wiring_profile {r : Record} (h : Wiring r) : r.ProfileWidthOK := by
  cases r <;> trivial

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSupplementResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- The typed payload reconstructed by the supplemental writer. -/
def appendRows (D : Directory) (extra : List Record) : Directory :=
  {D with records := D.records ++ extra}

theorem append_blocks (D : Directory) (extra : List Record) (h : ∀ r ∈ extra, Wiring r) :
    (appendRows D extra).blocks = D.blocks := by
  unfold Directory.blocks appendRows
  rw [List.filterMap_append]
  have he : extra.filterMap (fun r => match r with
    | Record.box id base copies stride => some (⟨base,copies,stride,D.boxes.getD id []⟩ : BoxBlock)
    | _ => none) = [] := List.filterMap_eq_nil_iff.mpr (fun r hr => by
      have hw := h r hr
      cases r <;> first | rfl | cases hw)
  exact (congrArg (_ ++ ·) he).trans (List.append_nil _)

theorem append_profile {D : Directory} (hd : D.ProfileWidths) (extra : List Record)
    (he : ∀ r ∈ extra, Wiring r) : (appendRows D extra).ProfileWidths := by
  intro r hr
  rcases List.mem_append.mp hr with ha | hb
  · exact hd r ha
  · exact wiring_profile (he r hb)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFactory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {D : ℕ} {K E : Type} [Field K] [Field E] (F : Factory D K)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ} (deep : F.floor+1+F.drop*T ≤ start) (count : F.fan^T*copies = R+1)
    (bottom : F.State (fun _ : Fin (GridHosts.tileCount axes gridDepth) =>
      copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- The retained input vertices in each actual flattened output of the public factory. -/
abbrev FactoryHosts :=
  ∀ q : (F.histories deep bottom T).Index,
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout

variable (hosts : FactoryHosts F axes gridDepth deep bottom)
    {Team Owners Param Gadget Hidden : Type}
    [Fintype Team] [Fintype Owners] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (tags : ∀ (q : (F.histories deep bottom T).Index) (_ : Fin (F.fan^T) → Hidden),
      Tracked Owners Param Gadget exp ((F.histories deep bottom T).term q).pack.layout)

/-- The actual grouped network and its private tables for one public history
and one array of private bottom choices. All exterior wires connect the
stored hosts of the original ordered processor fields. -/
noncomputable def factorySewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (F.histories deep bottom T).Index) (z : Fin (F.fan^T) → Hidden) :=
  let L := (flattenPack T ((F.histories deep bottom T).term q).pack).layout
  let retained := (Retains.parallel (fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm)).trans (hosts q)
  let h := GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos (F.fan^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane (tags q z).flat)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTapeBottom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts PhysicalEpochs VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r pins link k D q depth a regs w e width s copies groups : ℕ}
    (count : groups*copies = R+1)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w e width ≤ k+1)
    {order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

theorem product_teams {teams packs copies : ℕ} {E : Type*} [CommMonoid E]
    (e : Fin packs × Fin copies ≃ Fin teams) (v : Fin teams → E) :
    (∏ i, v i) = ∏ j, ∏ c, v (e (j,c)) := by
  have h := e.prod_comp v
  rw [Fintype.prod_prod_type] at h
  exact h.symm

/-- On all later literal tails, the true initial bundles' polynomial tensor
sum equals the substituted row of the physical input layout. The exterior
wire choices are shared across teams and the interior wires have already
been summed separately inside each routed verifier. -/
theorem tape_groups {Gadget E : Type} [Field E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (pin : Fin pins → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width))
      pins link (k+1) fit
    substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ i : Fin (groups), ∑ z : Fin copies → W.Hidden position,
        ((W.bundle position copies z).valued values).tensor (fun b =>
          FineView.extend (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count)
            (fun p _ => publicBits G p.1 pin ext p.2) (i,b)) := by
  intro G
  let state : ParseTable.State (Fin (k+1) × Bool) s := 0
  let d := Fin.last k
  rw [substituted_wired_queries]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  let team := (teamBlocks (groups) copies count).symm
  let value := fun u => MvPolynomial.map (Int.castRingHom E)
    (∑ int : Wires.Edge r regs w e width → Bool, ∏ j : Fin r, labelQuery d state (G.word pin ext int u j))
  refine Eq.trans ?_ ((product_teams team value).trans ?_)
  · apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro u _
    apply congrArg (MvPolynomial.map (Int.castRingHom E))
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  apply Finset.prod_congr rfl
  intro i _
  let y := fun b => FineView.extend (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count)
            (fun p _ => publicBits G p.1 pin ext p.2) (i,b)
  let fields := fun c => publicBits G (team (i,c)) pin ext
  refine Eq.trans ?_ (W.bundle_read position values copies y fields
    (fun c v => grouped_publicBits G Fintype.card_pos (groups) copies count pin ext i c v)).symm
  apply Finset.prod_congr rfl
  intro c _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine Eq.trans ?_ ((wired_queries_actual G d state (team (i,c)) pin ext).symm.trans ?_)
  · exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportHeaderRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA Packing.BottomReports

/-- The independently populated common directory and sparse-writer control scalars. -/
def ReportLayout.seed (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (m : ℕ → ℕ) : Prop :=
  m (l.frame+92)=l.control ∧ m (l.frame+90)=owned ∧ m (l.frame+95)=l.parameters ∧
  m (l.frame+81)=l.zeroAddr ∧ m (l.frame+44)=q.descriptors ∧
  m (l.control+17)=l.headers ∧ m (l.control+19)=l.bundleTable ∧
  m (l.control+22)=l.countWidth ∧ m (l.control+23)=l.fieldWidth ∧ m (l.control+24)=l.bodyCap ∧
  m (l.control+25)=q.packed ∧ m (l.control+26)=q.refs ∧ m (l.control+27)=l.gadgets

/-- All header arithmetic and native array cursors fit in this cell. -/
def ReportCell.headerFits {l : ReportLayout} (c : ReportCell l) (p w : ℕ) : Prop :=
  l.control+13<2^w ∧ p+6<2^w ∧ c.external+c.supplied<2^w ∧
  c.privateWires+c.supplied+l.gadgets*l.countWidth<2^w ∧
  l.bundleTable+6*(c.first+c.bundles.length)<2^w ∧ l.supplement+c.number*l.supplementStride<2^w

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportMemory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyBits TallySidecar Packing.BottomReports

/-- Cursors for one cell's compact tail, its binding packet and the persistent operand arrays. -/
structure LocalReportCursor extends ReportCursor where
  /-- Absolute next use-bit address in the team's supplied array. -/
  external : ℕ
  /-- Corresponding use address in the complete private assignment. -/
  privateUse : ℕ
  /-- Current output position within this cell's supplemental packet. -/
  supplement : ℕ
  /-- Number of supplemental checker records already emitted. -/
  previousRows : ℕ

/-- Exact local state advance from one genuine original bundle. -/
def LocalReportCursor.advance (a : LocalReportCursor) (b : ReportBundle) : LocalReportCursor :=
  ⟨a.toReportCursor.afterBundle b,a.external+b.useCount,a.privateUse+b.useCount,
    a.supplement+9*b.positions.length+6,a.previousRows+b.positions.length+1⟩

/-- One private box's staged lane in the immutable scalar field order. -/
def ReportBundle.relative (b : ReportBundle) (i : ℕ) := ((b.positions[i]?).map Position.stagedReportRel).getD 0

/-- Public strided checker rows emitted for this original bundle. -/
def ReportBundle.rows (b : ReportBundle) (q : LocalReportCursor) : List CellSparse.Record :=
  let f := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  f.rows b.relative b.positions.length ++ [f.zeroRow b.positions.length]

/-- Exact numerical memory image of the native bundle's three distinct outputs. -/
def ReportBundle.image (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) (m : ℕ → ℕ) : ℕ → ℕ :=
  let packed := Writer.write m q.packed (fields b.positions)
  let checked := Writer.write packed q.supplement ((b.rows q).flatMap CellSparse.Packet.record)
  (b.frame l q.toReportCursor q.external).image .unary checked

/-- The scalar address and capacity bounds for the true sidecar and its compact outputs. -/
structure ReportBundle.Input {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p description : ℕ) (m : ℕ → ℕ) : Prop where
  /-- The six-word row produced by the genuine public placement and stable grouping. -/
  header : CellPacket.WordsAt m p b.header.words
  /-- The complete private string, including its actual opaque box and marked site rows. -/
  received : ∀ j : Fin description, m (b.header.siteSlot+j.val)=
    (CellSparse.Packet.Source.siteWithTally l.fieldWidth l.bodyCap b.factors (bits l.fieldWidth b.positions) j).toNat
  /-- The opaque prefix fits in its common reservation. -/
  bodyRoom : (CellSparse.Packet.Source.boxBody b.factors).length ≤ l.bodyCap
  /-- Actual marked metadata fits in the delivered site slice. -/
  descriptionRoom : l.fieldWidth+l.bodyCap+(bits l.fieldWidth b.positions).length ≤ description
  /-- The site metadata width fits a machine word. -/
  width : l.fieldWidth ≤ w
  /-- All immutable numeric metadata fields fit in their declared bit width. -/
  values : TallySidecar.Fits l.fieldWidth b.positions
  /-- The physical public header fits. -/
  headerEnd : p+6<2^w
  /-- The supplied literal description interval fits. -/
  rawEnd : b.header.siteSlot+description<2^w
  /-- The packed metadata and raw literal intervals are disjoint. -/
  rawPacked : b.header.siteSlot+description ≤ q.packed ∨
    q.packed+1+3*b.positions.length ≤ b.header.siteSlot
  /-- Strided row writer bounds from the actual geometry and immutable marked positions. -/
  rowFit : (b.header.writer q.packed q.privateUse q.supplement q.previousRows).Fits w
    b.positions.length b.relative
  /-- Every indirect address and operand-count update fits. -/
  operandFit : (b.frame l q.toReportCursor q.external).Fits .unary w
  /-- The first packed scalar survives both later output arrays. -/
  outputAfter : q.packed<q.refs ∧ q.packed<q.descriptors

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomCoreChoices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse BottomGridBank DiagonalTallyCellReports

/-- The original unary wire selected in this source-major, copy-minor
occurrence. It is read from the fixed cell prefix before the count and use tail. -/
def Bundle.useChoice (b : Bundle) (pre : List Bool) (k : Fin b.useBits) : Bool :=
  let rc : Fin (count b.factors) × Fin b.header.copies := finProdFinEquiv.symm k
  lookup pre (b.header.boxBase+rc.2.val*b.header.stride+(selectedWires b.factors)[rc.1.val]'(by
    simpa only [selectedWires_length] using rc.1.isLt))

/-- Recover the address of the actual selected wire at its original copy. -/
theorem Bundle.useChoice_pair (b : Bundle) (pre : List Bool) (r : Fin (count b.factors)) (i : Fin b.header.copies) :
    b.useChoice pre (finProdFinEquiv (r,i)) = lookup pre
      (b.header.boxBase+i.val*b.header.stride+(selectedWires b.factors)[r.val]'(by simp)) := by
  simp only [useChoice,Equiv.symm_apply_apply]

/-- The unique use list computed from the old core, ordered by physical
bundle, original marked source and actual copy. -/
def useTape (pre : List Bool) (bs : List Bundle) := bs.flatMap fun b => List.ofFn (b.useChoice pre)

/-- The number of compact use bits is the exact sum of source-copy counts. -/
@[simp] theorem useTape_length (pre : List Bool) (bs : List Bundle) :
    (useTape pre bs).length = (bs.map Bundle.useBits).sum := by
  simp [useTape,List.length_flatMap]

/-- The declared box geometry and the observations of its original stages
and zero suffix in the fixed physical bank. -/
structure Bundle.CorePass (b : Bundle) (pre : List Bool) : Prop where
  /-- Actual distance between two copies of the physical box. -/
  stride : b.header.stride = bottomStride b.header.orig b.header.cap
  /-- The number of real marked sources fits the reserved use area. -/
  capacity : count b.factors ≤ b.header.cap
  /-- All copies lie inside the pre-report bank. -/
  extent : b.header.boxBase+b.header.copies*b.header.stride ≤ pre.length
  /-- Every staged original factor passes at its physical copy. -/
  staged : ∀ i : Fin b.header.copies, ∀ f ∈ stage b.header.orig b.factors,
    (f.observe (lookup pre) (b.header.boxBase+i.val*b.header.stride) i.val).isSome = true
  /-- The actual private zero factors force the whole unused report suffix. -/
  zero : ∀ i : Fin b.header.copies, ∀ k < b.header.cap-count b.factors,
    lookup pre (b.header.boxBase+i.val*b.header.stride+(b.header.orig+count b.factors+k)) = false

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedLiteralMatrix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open VPVNP

/-- The label printed on a real private sidecar is its coordinate in the
numbered coefficient table of the live reader. -/
noncomputable def signedLiteralCode {k s : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :
    GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1) ↪ ℕ :=
  (numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding

end ParseTable

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "body" => BottomGridBank.bodyBudget cap
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d ord pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

/-- A private entry is indexed by the original outer batch and tile, each of
which contains a bundle of copies of the same immutable factor description. -/
noncomputable def seedLiteralMatrix (bundles H : ℕ) :
    Fin (bundles*tiles) → Fin (seedDescriptionWidth n r axes d H body) → Bool :=
  fun j => W.seedTape pos code sites edges ports channels groups (ord (finProdFinEquiv.symm j).2) H

variable {bundles factor hw : ℕ} (j : Fin (bundles*GridHosts.tileCount axes d)) (mem : BurstRAM.Memory hw) (slot : ℕ)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyAlign
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize

/-- The length-only local-bank endpoint replaces just the initial records pointer
of the same ordinary source frame. -/
def Arena.alignedSeed {w : ℕ} (a : Arena) (pub : Arg → Word w) (m : Memory w) (p : ℕ) : Prop :=
  ({a with fresh := a.fresh+2*a.count} : Arena).seed pub m p

end DiagonalTallyRAM

namespace DiagonalTallyAllocation

open DiagonalTallyRAM

/-- The true scatter-record interval ends at the fixed subtotal address on every history. -/
def AfterTasks.arenaFor (a : AfterTasks) (count raw dim teams team width : ℕ) : Arena :=
  ⟨a.localBase-2*count,raw,dim,count,teams,team,width⟩

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportBitsRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord

/-- Each physical raw bit in a list occupies one ordinary word. -/
def literalBitsAt (m : ℕ → ℕ) (p : ℕ) (bs : List Bool) := CellPacket.WordsAt m p (bs.map Bool.toNat)

/-- Read a list of bundles in the same order as the actual use report tail. -/
def useBitsAt (m : ℕ → ℕ) : ℕ → List ReportBundle → Prop
  | _,[] => True
  | p,b::bs => (∀ i : Fin b.useCount,m (p+i.val)=(b.uses i).toNat) ∧
    useBitsAt m (p+b.useCount) bs

theorem ofFn_bits {n : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin n → Bool)
    (h : literalBitsAt m p (List.ofFn f)) (i : Fin n) : m (p+i.val)=(f i).toNat := by
  simpa using h ⟨i.val,by simp⟩

theorem count_bits {u H : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin u → Fin H → Bool)
    (h : literalBitsAt m p (List.ofFn fun g => List.ofFn (f g)).flatten) :
    ∀ g j, m (p+g.val*H+j.val)=(f g j).toNat := by
  induction u generalizing p with
  | zero => exact fun g => g.elim0
  | succ u ih =>
    rw [literalBitsAt,List.ofFn_succ,List.flatten_cons,List.map_append] at h
    intro g
    refine Fin.cases ?_ (fun i j => ?_) g
    · intro j
      simpa using ofFn_bits m p (f 0) h.left j
    · have hr : literalBitsAt m (p+H) (List.ofFn fun g => List.ofFn (f g.succ)).flatten := by
        simpa only [literalBitsAt,List.length_map,List.length_ofFn] using h.right
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (p+H) (fun g => f g.succ) hr i j

theorem use_bits (m : ℕ → ℕ) (p : ℕ) (bs : List ReportBundle)
    (h : literalBitsAt m p (bs.flatMap fun b => List.ofFn b.uses)) : useBitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [literalBitsAt,List.flatMap_cons,List.map_append] at h
    exact ⟨ofFn_bits m p b.uses h.left,ih (p+b.useCount) (by
      simpa only [literalBitsAt,List.length_map,List.length_ofFn,ReportBundle.useCount] using h.right)⟩

/-- Checking a fixed-width gadget multiplicity forces every physically guessed digit of it. -/
theorem countBits_unique {n : ℕ} (a b : Fin n → Bool)
    (h : value (List.ofFn a)=value (List.ofFn b)) : a=b :=
  List.ofFn_injective (eq_of_length_value (by simp) h)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalCellReportCountChoice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse VPVNP.TapeWord VPVNP.BurstRAM

open scoped Classical

theorem bank_words (pre tail : List Bool) :
    literalBitsAt (fun i => (lookup (pre++tail) i).toNat) pre.length tail := by
  intro i
  have hi : i.val < tail.length := by simpa using i.isLt
  simp [lookup,List.head?_drop,hi]

/-- Actual bit-bank readback of the supplemental count and use choices,
separating the RAM array address from the index in the private assignment. -/
theorem ReportCell.bankRead {l : ReportLayout} (c : ReportCell l) (pre : List Bool) :
    (∀ g j, lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val) = c.counts g j) ∧
      useBitsAt (fun i => (lookup (pre++c.bits) i).toNat) (pre.length+l.gadgets*l.countWidth) c.bundles := by
  let m := fun i => (lookup (pre++c.bits) i).toNat
  have hh : literalBitsAt m pre.length c.bits := bank_words pre c.bits
  rw [literalBitsAt,ReportCell.bits,List.map_append] at hh
  refine ⟨fun g j => ?_,OAI.Computability.BorderVNP.DiagonalTallyCellReports.use_bits m _ _ ?_⟩
  · have b := OAI.Computability.BorderVNP.DiagonalTallyCellReports.count_bits m pre.length c.counts hh.left g j
    change (lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val)).toNat = (c.counts g j).toNat at b
    cases hv : lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val) <;>
      cases hf : c.counts g j <;> simp [hv,hf] at b ⊢
  · simpa [literalBitsAt,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const] using hh.right

/-- The unique count spelling for every ID, including IDs occurring zero times. -/
noncomputable def observationCounts (obs : List (Bool × Option ℕ)) (g d : ℕ) : Fin g → Fin d → Bool :=
  fun i => VPVNP.RAMSerialization.wordBits d ⟨(obs.filterMap Prod.snd).count i.val % 2^d,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem count_value (obs : List (Bool × Option ℕ)) (g d : ℕ)
    (hfit : ∀ i : Fin g, (obs.filterMap Prod.snd).count i.val < 2^d) (i : Fin g) :
    value (List.ofFn (observationCounts obs g d i)) = (obs.filterMap Prod.snd).count i.val :=
  (value_wordBits ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt (hfit i))

/-- At a fixed local observation the actual native count check passes exactly
on its canonical finite-width spelling. Range-checking includes zero-valued
gadget rows. -/
theorem ReportCell.checkedCounts {l : ReportLayout} (c : ReportCell l) (pre : List Bool)
    (obs : List (Bool × Option ℕ)) (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth) :
    countsValid (lookup (pre++c.bits)) (countFields pre.length l.gadgets l.countWidth) obs ↔
      c.counts = observationCounts obs l.gadgets l.countWidth := by
  let fields := countFields pre.length l.gadgets l.countWidth
  have hlen : fields.length = l.gadgets := countFields_length ..
  have hd (i : Fin fields.length) : word (lookup (pre++c.bits)) fields[i] =
      value (List.ofFn (c.counts (Fin.cast hlen i))) := by
    have r : fields[i] = List.ofFn (fun j : Fin l.countWidth => pre.length+i.val*l.countWidth+j.val) := by
      change (List.ofFn (fun k : Fin l.gadgets => List.ofFn (fun j : Fin l.countWidth =>
        pre.length+k.val*l.countWidth+j.val)))[i.val] = _
      rw [List.getElem_ofFn]
    rw [r,OAI.Computability.BorderVNP.DiagonalTallyOperandArray.word_eq_value,List.map_ofFn]
    exact congrArg value (congrArg List.ofFn (funext fun j => (c.bankRead pre).1 (Fin.cast hlen i) j))
  constructor
  · intro h
    funext i
    apply countBits_unique
    rw [count_value _ _ _ fit i]
    let z := Fin.cast hlen.symm i
    have eq := (hd z).symm.trans (h.2 z).symm
    have cast : Fin.cast hlen z = i := Fin.ext rfl
    rw [cast] at eq
    exact eq
  · intro h
    refine ⟨fun i hi => (range i hi).trans_eq hlen.symm,fun z => ?_⟩
    rw [hd z,h,count_value _ _ _ fit]
    rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSignedTags
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube BorderVNP.Cube.Tally VPVNP.BurstRAM

/-- Every reported cube ID, materialization, counter initialization and occurrence scan is deterministic. -/
theorem signedOccurrences_deterministic : signedOccurrences.deterministic = true := by decide

theorem header_native (n bits : ℕ) : (CubeHeaderInstall.install n bits).nativeOnly = true := by
  have rep (op : PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).nativeOnly = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.nativeOnly, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.nativeOnly,rep,
    show CubeHeaderInstall.setup.nativeOnly=true by decide,show HeaderInstall.width.nativeOnly=true by decide,
    show CubeHeaderInstall.nextWidth.nativeOnly=true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).nativeOnly=true by decide,Bool.and_self]

theorem groups_native (n bits : ℕ) : (scheduleGroups n bits).nativeOnly = true := by
  simp only [scheduleGroups,Code.block,Code.nativeOnly,header_native,
    show LabelIndex.directoryProgram.nativeOnly = true by decide,show NativeIntervals.prepare.nativeOnly=true by decide,
    show CubePowers.install.nativeOnly=true by decide,show HeaderDecode.program.nativeOnly=true by decide,
    show CubeLengths.minimum.nativeOnly=true by decide,show GroupWeights.checkedSchedule.nativeOnly=true by decide,
    show CellBanks.install.nativeOnly=true by decide,show PairDirectory.directory.nativeOnly=true by decide,
    show Transmission.DataWriter.program.nativeOnly=true by decide,show SharedRows.program.nativeOnly=true by decide,
    Bool.and_self]

theorem owned_native (n b h K s : ℕ) : (TeamRows.ownedGroups n b h K s).nativeOnly = true := by
  have strict := (LocalRow.strictChecked n b h K s).nativeOnly_of_unsigned (LocalRow.strictChecked_unsigned ..)
  have diag := (LocalRow.diagonalChecked n b h K s).nativeOnly_of_unsigned (LocalRow.diagonalChecked_unsigned ..)
  simp only [TeamRows.ownedGroups,TeamRows.scan,TeamRows.body,TeamRows.select,TeamRows.strictRole,TeamRows.diagonalRole,
    Code.block,Code.nativeOnly,OwnedStages.strictSide_nativeOnly,OwnedStages.diagonalSide,OwnedStages.singleStage_nativeOnly,
    strict,diag,Bool.and_self,Bool.true_and]
  rfl

/-- All preparations, even the binary selector and routing guesses, use no private bursts.
The only such bursts in the signed evaluator occur in the subsequent cell dispatcher. -/
theorem signedPrepare_nativeOnly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (prepareExpansion epochPlacement (scheduleGroups n (selectorWidth n K h))
      (signedInputs id (TeamRows.ownedGroups n b h K s))).nativeOnly = true := by
  have constants := (CubeConstants.install id).nativeOnly_of_unsigned (CubeConstants.install_unsigned id).1
  simp only [prepareExpansion,signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.nativeOnly,groups_native,constants,owned_native,
    show epochPlacement.nativeOnly = true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,
    show route.nativeOnly=true by decide,show Padding.verify.nativeOnly=true by decide,
    show HostScatter.program.nativeOnly=true by decide,show Packing.BundleDirectory.program.nativeOnly=true by decide,
    show CellControlRows.program.nativeOnly=true by decide,show DiagonalTallyCellReports.prepareCellReports.nativeOnly=true by decide,
    show FragmentRows.program.nativeOnly=true by decide,show FragmentBucket.program.nativeOnly=true by decide,
    show TypedTaskBuilder.program.nativeOnly=true by decide,show CellPacket.Supplement.Batch.entry.nativeOnly=true by decide,
    show SparseExterior.prepare.nativeOnly=true by decide,
    show TypedBatch.entry.nativeOnly=true by decide,Bool.and_self]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePhysicalAlignedClaims
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand supplied)

variable {w : ℕ}

/-- Data in the genuine pre-allocation memory used by the compiled subtotal allocator. -/
structure AlignedAllocationInput (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- The real source counts, width, team and allocation base. -/
  seed : a.alignedSeed pub m p
  /-- Actual arithmetic and scratch bounds. -/
  fit : a.Fits w (pub 0).val
  /-- The extended-frame fields are addressable. -/
  frameFit : (pub 0).val+101 < 2^w
  /-- Every descriptor has its actual stored coordinate, place and digit words. -/
  operands : supplied m a.fresh p os
  /-- The allocation does not overwrite any operand-source word. -/
  operandsDisjoint : ∀ q, operandReads p os q → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34
  /-- All common-broadcast source bits are preserved by allocation. -/
  broadcastDisjoint : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34
  /-- The physical descriptor count matches its list. -/
  count : os.length = a.count
  /-- Each coordinate is in the tally array. -/
  coords : ∀ o∈os, o.pair.1 < a.dim
  /-- All local integer increments fit the machine words. -/
  sums : ∀ c<a.dim, a.localRow os c < 2^w
  /-- The common fields are actual words of the allocated input tape. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- There is one field for every team and coordinate. -/
  number : xs.length = a.teams*a.dim
  /-- Each broadcast field has the chosen bit width. -/
  lengths : ∀ bs∈xs, bs.length = a.width

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalFrozenSignedLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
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
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link)
    {reserve o field : ℕ} (t : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "ext" u => Allocation.fields (old u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (ext u)
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
local notation3 (prettyPrint := false) "data" => reader.startupSitesWith physical P S place fit dir boot st bootBits
  geometryBits strings L.header

/-- One array of literal fields is fixed before the public pin and external wire
assignment. Its gate stripe contains the actual serialized fixed-address table.
The remaining field carries precisely the routed verifier's own private codes. -/
noncomputable def ChosenReader.frozenSignedData : SiteData R r 64 32 rw a := data

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

variable {siteCap edgeCap portCap cellCount levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin cellCount) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap cellCount levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (frame dest sourceBase stride reportGap digits : ℕ) (before placed : ℕ → ℕ)

local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow sourceBase stride reportGap dB gx digits).eval x (.inr j,bit))

section PhysicalBoot

open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

variable (task : Fin (R+1) → SignedTaskArena.Layout) (rawBase teamBase totalBase : Fin (R+1) → ℕ)
    (cubeD cubeN blocks box lanes symbols : ℕ)
local notation3 (prettyPrint := false) "signedOld" u => (task u).extension (rawBase u) (teamBase u) (totalBase u) (old u)

local notation3 (prettyPrint := false) "overlay₀" v => CubeHeaderInstall.jointFields v fresh reserve (Table.size t) o field
  off ell cubeD cubeN blocks box lanes symbols

end PhysicalBoot

end Diagonal

end BorderVNP
end Computability
end OAI

end


