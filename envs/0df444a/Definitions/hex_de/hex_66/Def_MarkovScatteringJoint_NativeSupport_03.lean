-- Prove2me | Definitions.hex_de.hex_66.Def_MarkovScatteringJoint_NativeSupport_03
-- name    : MarkovScatteringJoint_NativeSupport_03
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:54:39.746628+00:00
-- url     : https://prove2.me/theorems/de6618f9-5877-4671-8295-435a4c1a83d6
-- title:
--   Native electron–photon support from ParticleFamilyE8
-- statement:
--   Source context for the measured electron–photon line, carrying these native mathematical modules and their certified helper results: ParticleFamilyE8.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleFamilyE8.lean

import Definitions.hex_6c.hex_c0.Def_MarkovScatteringJoint_NativeSupport_02
import Mathlib.Tactic.NormNum

section

/-! The E8 root set and the E6 × A2 reflection walk in Bourbaki coordinates.
Finite checks verify reflection formulas, label invariance and descent.
Their correctness is independent of how the tables were produced. -/

namespace MarkovScattering.ParticleFamily.E8

open scoped BigOperators
open E8Data

abbrev Coord := Fin 8 → ℤ

abbrev Root := Fin 240

abbrev Generator := Fin 8

/-- Bourbaki E8 diagram with simple-root order 1 through 8. -/
def bonds : List (Fin 8 × Fin 8) :=
  [(0,2),(2,3),(3,4),(4,5),(5,6),(6,7),(1,3)]

/-- The invariant inner product in the simple-root basis. -/
def pairing (x y : Coord) : ℤ :=
  2 * ((List.finRange 8).map fun i => x i * y i).sum -
    (bonds.map fun (i,j) => x i * y j + x j * y i).sum

def simple (i : Generator) : Coord := fun j => if i = j then 1 else 0

def reflect (a x : Coord) : Coord :=
  let c := pairing x a
  fun k => x k - c * a k

def root (x : Root) : Coord := fun j => (rootEntry (8*x.val+j.val) : ℤ) - 8

/-- Six leading Bourbaki generators and two orthogonal A2 generators. -/
def subsystemSimple (i : Generator) : Coord :=
  if i.val < 6 then simple i else familySimpleRows (Fin.ofNat 2 (i.val-6))

def ambientAction (i : Generator) (x : Root) : Root :=
  Fin.ofNat 240 (ambientTransition (8*x.val+i.val))

def subsystemAction (i : Generator) (x : Root) : Root :=
  Fin.ofNat 240 (subsystemTransition (8*x.val+i.val))

/-- Batch a finite certificate check into list operations. -/
private theorem all_roots (P : Root → Bool) (h : (List.finRange 240).all P = true) (x : Root) :
    P x = true := (List.all_eq_true.mp h) x (by simp)

private theorem all_generators (P : Generator → Bool) (h : (List.finRange 8).all P = true)
    (i : Generator) : P i = true := (List.all_eq_true.mp h) i (by simp)

private def checkCoordinates (s : Generator → Coord) (f : Generator → Root → Root) (x : Root) : Bool :=
  (List.finRange 8).all fun i =>
    let y := reflect (s i) (root x)
    (List.finRange 8).all fun j => root (f i x) j == y j

private theorem coordinates_of_check (s : Generator → Coord) (f : Generator → Root → Root)
    (h : (List.finRange 240).all (checkCoordinates s f) = true) (i : Generator) (x : Root) :
    root (f i x) = reflect (s i) (root x) := by
  funext j
  have hx := all_roots _ h x
  have hi := all_generators _ hx i
  have hj := all_generators _ hi j
  exact of_decide_eq_true hj

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem ambient_coordinates (i : Generator) (x : Root) :
    root (ambientAction i x) = reflect (simple i) (root x) :=
  coordinates_of_check _ _ (by decide) i x

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem subsystem_coordinates (i : Generator) (x : Root) :
    root (subsystemAction i x) = reflect (subsystemSimple i) (root x) :=
  coordinates_of_check _ _ (by decide) i x

private theorem involutive_of_check (f : Generator → Root → Root)
    (h : (List.finRange 240).all (fun x => (List.finRange 8).all
      fun i => decide (f i (f i x) = x)) = true) (i : Generator) :
    Function.Involutive (f i) :=
  fun x => of_decide_eq_true (all_generators _ (all_roots _ h x) i)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem ambient_involutive (i : Generator) : Function.Involutive (ambientAction i) :=
  involutive_of_check _ (by decide) i

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem subsystem_involutive (i : Generator) : Function.Involutive (subsystemAction i) :=
  involutive_of_check _ (by decide) i

def reflection (f : Generator → Root → Root) (hf : ∀ i, Function.Involutive (f i))
    (i : Generator) : Equiv.Perm Root :=
  ⟨f i, f i, hf i, hf i⟩

def walk (f : Generator → Root → Root) (hf : ∀ i, Function.Involutive (f i))
    (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk Root Generator where
  reflection := reflection f hf
  involutive := hf
  rate := rate
  nonneg i := (pos i).le
  total_pos := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty

def ambientWalk := walk ambientAction ambient_involutive

def subsystemWalk := walk subsystemAction subsystem_involutive

private def depthAmbient (x : Root) : ℕ := ambientDepth x.val

private def nextAmbient (x : Root) : Generator := Fin.ofNat 8 (ambientNext x.val)

def component (x : Root) : Fin 4 := Fin.ofNat 4 (componentLabel x.val)

private def depthSubsystem (x : Root) : ℕ := componentDepth x.val

private def nextSubsystem (x : Root) : Generator := Fin.ofNat 8 (componentNext x.val)

private def certificate_of_checks {L : Type*} [DecidableEq L]
    (f : Generator → Root → Root) (l : Root → L) (rep : L → Root)
    (depth : Root → ℕ) (next : Root → Generator)
    (hinv : (List.finRange 240).all (fun x => (List.finRange 8).all
      fun i => decide (l (f i x) = l x)) = true)
    (hzero : (List.finRange 240).all
      (fun x => decide (depth x = 0 → x = rep (l x))) = true)
    (hdesc : (List.finRange 240).all
      (fun x => decide (0 < depth x → depth (f (next x) x) < depth x)) = true) :
    ClassCertificate f l where
  representative := rep
  depth := depth
  nextMove := next
  preserves i x := of_decide_eq_true (all_generators _ (all_roots _ hinv x) i)
  depth_zero x := of_decide_eq_true (all_roots _ hzero x)
  descends x := of_decide_eq_true (all_roots _ hdesc x)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def ambientCertificate : ClassCertificate ambientAction (fun _ => ()) :=
  certificate_of_checks _ _ (fun _ => ambientSeed) depthAmbient nextAmbient
    (by decide) (by decide) (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def subsystemCertificate : ClassCertificate subsystemAction component :=
  certificate_of_checks _ _ componentSeed depthSubsystem nextSubsystem
    (by decide) (by decide) (by decide)

/-- The ambient simple-reflection walk has one communicating class. -/
theorem ambient_communicates (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i) (x y : Root) :
    (ambientWalk rate pos).Communicates x y :=
  (ambientCertificate.communicates_iff (ambientWalk rate pos) pos _ x y).2 rfl

/-- The E6 × A2 communicating classes do not depend on the positive rates. -/
theorem subsystem_communicates_iff (rate : Generator → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : Root) : (subsystemWalk rate pos).Communicates x y ↔ component x = component y :=
  subsystemCertificate.communicates_iff (subsystemWalk rate pos) pos _ x y

theorem subsystem_preserves (i : Generator) (x : Root) :
    component (subsystemAction i x) = component x :=
  subsystemCertificate.preserves i x

def componentSize (c : Fin 4) : ℕ :=
  ((List.finRange 240).filter fun x => component x == c).length

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem component_sizes : ∀ c, componentSize c = (![6,72,81,81] : Fin 4 → ℕ) c := by decide

end MarkovScattering.ParticleFamily.E8

end


