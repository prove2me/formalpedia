-- Prove2me | Definitions.hex_c4.hex_f8.Def_SscCheckedChild
-- name    : SscCheckedChild
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:14.151642+00:00
-- url     : https://prove2.me/theorems/c4f84862-06d2-510a-8cbb-97c7ced2368a
-- title:
--   Greedy placement in the numerical directory
-- statement:
--   Identify the colors, slots, and group geometry of an accepted placement with its tape-side representation.

import Definitions.hex_71.hex_23.Def_SscBirthDirectory
import Definitions.hex_ed.hex_95.Def_SscGreedySchedule
import Definitions.hex_15.hex_fe.Def_SscArrayTree

namespace Ssc.D1.CheckedChild

variable {A : Type} (G : PortNetwork A) {a Δ : ℕ} (valid : G.Valid Δ)
def ends (j : Fin G.edges) := (portOwner G.leftPort valid.1 j,portOwner G.rightPort valid.2.1 j)

def group (i : Fin a) (g : Fin 64) : ChildGeometry.Group G.left G.right G.edges a where
  colors := greedyColoring (ends G valid) (64^a) (Nat.pow_pos (by decide : 0<64))
  place := (greedyPlan G a Δ valid).place
  coord := i
  target := g

theorem layout (i : Fin a) (g : Fin 64) :
    (group G valid i g).layout=(greedyPlan G a Δ valid).layoutAt i := rfl

theorem packed (i : Fin a) (g : Fin 64) :
    (group G valid i g).tape=PackingPlanMachine.answer (a:=a) (ends G valid) := by
  unfold ChildGeometry.Group.tape LayoutView.stored PackingPlanMachine.answer
  dsimp only [group]
  apply congrArg (WordCode.WordRecords.framed _)
  simp only [WordCode.WordFunction.packed,List.ofFn_eq_map]; rfl

variable {s u : ℕ} (pass : (greedyPlan G a Δ valid).Pass s u Δ)
abbrev placement := (greedyPlan G a Δ valid).checked s u Δ valid pass

include pass in
theorem volume : packetCopies G.edges a*4096^a*2^a≤3*G.edges := pass.2.2.2.2.2.2.2.2.1

def forShift (t : Grid a) (active : activeShift u t) (g : Fin 64) :=
  group G valid ⟨gridLevel t,active.2.trans_le (placement G valid pass).digit⟩ g

theorem layoutAt (t : Grid a) (active : activeShift u t) (g : Fin 64) :
    (forShift G valid pass t active g).layout=nodeLayout (placement G valid pass).place (fun i z=>z.2 i) (placement G valid pass).digit t active := rfl

theorem rows (t : Grid a) (active : activeShift u t) (g : Fin 64) :
    let B := forShift G valid pass t active g
    (∀v,∀j∈G.leftPort v,B.layout.rowSide j=B.leftColors v) ∧
      (∀v,∀j∈G.rightPort v,B.layout.colSide j=B.rightColors v) :=
  ⟨(placement G valid pass).leftPorts _,(placement G valid pass).rightPorts _⟩

theorem selected {T : Type} (s d : ℕ) (G : PortNetwork T) (P : CallPlacement G) (chosen : greedySchedule s d G=some P) :
    let a := packetLogSize (Nat.clog 2 s) d
    let u := phaseWidth (Nat.clog 2 s) d
    let Δ := integerDegreeLimit s
    ∃valid : G.Valid Δ,∃pass : (greedyPlan G a Δ valid).Pass s u Δ,P=placement G valid pass := by
  dsimp only
  dsimp only [greedySchedule] at chosen
  split at chosen <;> try contradiction
  split at chosen <;> try contradiction
  split at chosen <;> try contradiction
  exact ⟨_,_,(Option.some.inj chosen).symm⟩

end Ssc.D1.CheckedChild


