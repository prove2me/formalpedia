-- Prove2me | Definitions.hex_ed.hex_95.Def_SscGreedySchedule
-- name    : SscGreedySchedule
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:52.920408+00:00
-- url     : https://prove2.me/theorems/ed950b6e-4529-511a-ba58-576bf2ae631d
-- title:
--   A finite, input-computed packet placement schedule
-- statement:
--   Natural-number degree computation, edge ranking, vertex coloring and numerical guard checks construct the placement or stop at the leaf threshold.

import Definitions.hex_14.hex_d7.Def_SscSchedule

namespace Ssc.D1

/-- Search down from a known upper bound for the least tenth power reaching the target. -/
def tenthCeiling (target : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => if target≤m^10 then tenthCeiling target m else m+1

def integerDegreeLimit (s : ℕ) := tenthCeiling (s^9) s

/-- The fixed number of parallel packet copies at one depth. -/
def packetCopies (edges a : ℕ) := 2*edges/((64^a*64^a)*2^a)+1

/-- The formula is total even for a graph that fails the loading bound. On valid
packing inputs no class index wraps around. -/
def assignedSlot {n a H : ℕ} (pos : 0<H) (labels : Fin n → Labels a 64) (e : Fin n) :
    (Fin H × Labels a 64) × Fin (2^a) :=
  let v := (indexInClass labels e).val
  let cap : Fin (H*2^a) := ⟨v%(H*2^a),Nat.mod_lt _ (Nat.mul_pos pos (Nat.two_pow_pos _))⟩
  let nslot := finProdFinEquiv.symm cap
  let oriented := packetSlots ((nslot.1,labels e),slotDigits nslot.2)
  (oriented.1, slotDigits.symm oriented.2)

/-- Data computed solely from the current graph's port lists and the numerical width. -/
structure GreedyPlan {A : Type} (G : PortNetwork A) (a : ℕ) where
  place : Fin G.edges → (Fin (packetCopies G.edges a) × Labels a 64) × Fin (2^a)
  leftGroup : Fin a → Fin G.left → Fin 64
  rightGroup : Fin a → Fin G.right → Fin 64

def greedyPlan {A : Type} (G : PortNetwork A) (a Δ : ℕ) (valid : G.Valid Δ) : GreedyPlan G a :=
  let ends := fun e => (portOwner G.leftPort valid.1 e,portOwner G.rightPort valid.2.1 e)
  let colors := greedyColoring ends (64^a) (Nat.pow_pos (by decide : 0<64))
  ⟨assignedSlot (Nat.zero_lt_succ _) (fun e => labelDigits (edgeColor ends colors e)),
    fun i v => finFunctionFinEquiv.symm (colors.1 v) i,
    fun i v => finFunctionFinEquiv.symm (colors.2 v) i⟩

namespace GreedyPlan

variable {A : Type} {G : PortNetwork A} {a : ℕ} (plan : GreedyPlan G a)

def layoutAt (i : Fin a) : TileLayout (Fin (packetCopies G.edges a) × Labels a 64) G.edges a 64 :=
  ⟨plan.place,fun key => key.2 i,i⟩

/-- All guards are finite tests on the computed placement. They include the quantitative
bounds used down the recursion, so an invalid proposal never produces a recursive call. -/
def Pass (s u Δ : ℕ) : Prop :=
  0<G.edges ∧ 0<u ∧ u≤G.edges ∧ u≤a ∧ 2*2^a≤Δ ∧ (∀ x y, plan.place x=plan.place y → x=y) ∧
    (∀ (i : Fin a) v, ∀ e∈G.leftPort v, (plan.layoutAt i).rowSide e=plan.leftGroup i v) ∧
    (∀ (i : Fin a) v, ∀ e∈G.rightPort v, (plan.layoutAt i).colSide e=plan.rightGroup i v) ∧
    packetCopies G.edges a*(64*64)^a*2^a≤3*G.edges ∧ (2^a)^1000≤s ∧
    ∀ (i : Fin a) g, 8*(plan.layoutAt i).edgeCount g≤G.edges

instance passDecidable (s u Δ : ℕ) : Decidable (plan.Pass s u Δ) := by
  letI : DecidableEq (Labels a 64) := fun x y => decidable_of_iff (∀ i, x i=y i) funext_iff.symm
  letI : Decidable (∀ x y : Fin G.edges, plan.place x=plan.place y → x=y) := inferInstance
  letI : Decidable (∀ (i : Fin a) v, ∀ e∈G.leftPort v, (plan.layoutAt i).rowSide e=plan.leftGroup i v) := inferInstance
  letI : Decidable (∀ (i : Fin a) v, ∀ e∈G.rightPort v, (plan.layoutAt i).colSide e=plan.rightGroup i v) := inferInstance
  letI : Decidable (∀ (i : Fin a) g, 8*(plan.layoutAt i).edgeCount g≤G.edges) := inferInstance
  unfold Pass
  infer_instance

def checked (s u Δ : ℕ) (valid : G.Valid Δ) (pass : plan.Pass s u Δ) : CallPlacement G :=
  { a := a
    u := u
    copies := packetCopies G.edges a
    degreeBound := Δ
    valid := valid
    packetDegree := pass.2.2.2.2.1
    positive := pass.2.1
    width := pass.2.2.1
    digit := pass.2.2.2.1
    place := plan.place
    injective := fun {_ _} h => pass.2.2.2.2.2.1 _ _ h
    leftGroup := plan.leftGroup
    rightGroup := plan.rightGroup
    leftPorts := pass.2.2.2.2.2.2.1
    rightPorts := pass.2.2.2.2.2.2.2.1
    shrink := fun i g => by
      have h := pass.2.2.2.2.2.2.2.2.2.2 i g
      have pos := pass.1
      change (plan.layoutAt i).edgeCount g<G.edges
      omega }

end GreedyPlan

instance decidablePortValidity {A : Type} (G : PortNetwork A) (Δ : ℕ) : Decidable (G.Valid Δ) := by
  unfold PortNetwork.Valid
  infer_instance

/-- A schedule which computes and checks one placement using integer arithmetic. -/
def greedySchedule {A : Type} (s depth : ℕ) (G : PortNetwork A) : Option (CallPlacement G) :=
  let logSize := Nat.clog 2 s
  let a := packetLogSize logSize depth
  let u := phaseWidth logSize depth
  let Δ := integerDegreeLimit s
  if leafThreshold s logSize<G.edges then
    if valid : G.Valid Δ then
      let plan := greedyPlan G a Δ valid
      if h : plan.Pass s u Δ then some (plan.checked s u Δ valid h) else none
    else none
  else none

end Ssc.D1


