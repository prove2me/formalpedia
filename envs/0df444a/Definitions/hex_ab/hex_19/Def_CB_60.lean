-- Prove2me | Definitions.hex_ab.hex_19.Def_CB_60
-- name    : CB_60
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:54.834142+00:00
-- url     : https://prove2.me/theorems/ab195f09-480f-5c0e-84c6-e8dfba44f60b
-- title:
--   Coordinating Boundaries library, part 60
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.Iface.Comp`, `Solutions.Iface.M2`, `Solutions.Iface.M2S` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_f6.hex_a7.Def_CoordBoundaries_Throughput_StageLP
import Definitions.hex_81.hex_77.Def_CoordBoundaries_Throughput_GlobalRounding
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
open Smp
end CoordBoundaries.Throughput.Alg
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
def jl {n : ℕ} (C : Finset (Fin n)) : List ℕ := (C.sort (· ≤ ·)).map Fin.val
abbrev Arc := ℕ × ℕ × Option ℕ
abbrev WArc := ℕ × ℕ × Option ℕ × (ℕ × ℕ)
abbrev WDag := List WArc
def withW (G : List Arc) (ws : List (ℕ × ℕ)) : WDag :=
  List.zipWith (fun a w => (a.1, a.2.1, a.2.2, w)) G ws
noncomputable def wOf (a : WArc) : ℝ := qOf a.2.2.2
noncomputable def outW (G : WDag) (v : ℕ) : ℝ := ((G.filter fun a => a.1 == v).map wOf).sum
noncomputable def inW (G : WDag) (v : ℕ) : ℝ := ((G.filter fun a => a.2.1 == v).map wOf).sum
noncomputable def labW (G : WDag) (j : ℕ) : ℝ := ((G.filter fun a => a.2.2.1 == some j).map wOf).sum
def topNode (G : WDag) : ℕ := (G.map fun a => a.2.1).foldr max 0
def FlowOK (G : WDag) : Prop :=
  (∀ a ∈ G, a.1 < a.2.1) ∧ ∀ v, v ≠ 0 → v ≠ topNode G → inW G v = outW G v
noncomputable def walks (G : WDag) : ℕ → ℕ → List (List ℕ × ℝ)
  | 0, _ => [([], 1)]
  | f + 1, v =>
    if outW G v = 0 then [([], 1)] else
      (G.filter fun a => a.1 == v).flatMap fun a =>
        (walks G f a.2.1).map fun w => (a.2.2.1.toList ++ w.1, wOf a / outW G v * w.2)
noncomputable def walkLaw (n : ℕ) (G : WDag) (C : Finset (Fin n)) : ℝ :=
  (((walks G G.length 0).filter fun w => jobsF n w.1 = C).map fun w => w.2).sum
abbrev StL := List ℕ × (ℕ × ℕ) × WDag
abbrev PiA := List ((List ℕ × List (List ℕ)) × (ℕ × ℕ))
abbrev OutL := List (List (ℕ × ℕ)) × List (List ℕ) × List (List StL) × PiA
def szOut (d : OutL) : ℕ :=
  d.2.2.1.length + (d.2.2.1.map fun bl => (bl.map fun st => st.2.2.length + 1).sum).sum
variable {I : Instance} {P : Partition I.T}
noncomputable def yOf (d : OutL) : Marg I P := fun j k => qOf ((d.1.getD j []).getD k (0, 1))
def famOf (l : List (List ℕ)) : Fin P.len → Finset (Fin I.n) := fun k => jobsF I.n (l.getD k [])
def HOf (d : OutL) : Fin P.len → Finset (Fin I.n) := famOf (I := I) (P := P) d.2.1
noncomputable def xOf (d : OutL) : Fin P.len → Finset (Fin I.n) → ℝ := fun k C =>
  ((d.2.2.1.getD k []).map fun st => qOf st.2.1 * walkLaw I.n st.2.2 C).sum
noncomputable def piOf (d : OutL) (U : Finset (Fin P.len)) (C : Tuple I P) : ℝ :=
  if ∀ B, B ∉ U → C B = ∅ then
    match d.2.2.2.lookup ((U.sort (· ≤ ·)).map Fin.val, (U.sort (· ≤ ·)).map fun B => jl (C B)) with
    | none => 0
    | some e => qOf e
  else 0
def lastH (P : Partition I.T) (Hsl : List (List (List ℕ))) : List (List ℕ) :=
  Hsl.getLastD (List.replicate P.len [])
def BlkOK (I : Instance) (P : Partition I.T) (K : ℕ) (d : OutL) : Prop :=
  d.1.length = I.n ∧ (∀ row ∈ d.1, row.length = P.len) ∧ d.2.1.length = P.len ∧
  d.2.2.1.length = P.len ∧
  ∀ k : Fin P.len,
    (∀ st ∈ d.2.2.1.getD k [], st.1 = jl (jobsF I.n st.1)) ∧
    ((d.2.2.1.getD k []).map fun st => jobsF I.n st.1).Nodup ∧
    (∀ A : Finset (Fin I.n), A ⊆ HOf (P := P) d k ↔ ∃ st ∈ d.2.2.1.getD k [], jobsF I.n st.1 = A) ∧
    ∀ st ∈ d.2.2.1.getD k [], FlowOK st.2.2 ∧ qOf st.2.1 = outW st.2.2 0 ∧
      (∀ a ∈ st.2.2, ∀ j, a.2.2.1 = some j → j < I.n) ∧
      (0 < qOf st.2.1 →
        (∀ C, walkLaw I.n st.2.2 C ≠ 0 →
          C ∈ P.configs K k ∧ C ∩ HOf (P := P) d k = jobsF I.n st.1) ∧
        ∀ j : Fin I.n, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C),
          walkLaw I.n st.2.2 C = labW st.2.2 j / qOf st.2.1)
def StoreBy (wit : ℕ × ℕ × ℕ × List ℕ × LInst → LSched) (fuel : ℕ) {K : ℕ}
    (s : ConfigSol I P K) : Prop :=
  ∀ k C, C ∈ P.configs K k → s.store k C = schedOf I (wit (fuel, P.lo k, P.hi k, jl C, ofInst I))
def Colorful (ρs : List (List ℕ)) {n : ℕ} (C : Finset (Fin n)) : Prop :=
  ∃ ρ ∈ ρs, ∀ a ∈ C, ∀ b ∈ C, ρ.getD (a : ℕ) 0 = ρ.getD (b : ℕ) 0 → a = b
def SuppD (ρs : List (List ℕ)) (x : Fin P.len → Finset (Fin I.n) → ℝ) : Prop :=
  ∀ k C, ¬ Colorful ρs C → x k C = 0
def StageSetD (P : Partition I.T) (K Δ q : ℕ) (ρs : List (List ℕ))
    (Hs : List (Fin P.len → Finset (Fin I.n))) : Set (Marg I P) :=
  {y | P.BaseOK K Δ q y ∧ (∃ x, P.IsCopy K y x ∧ SuppD ρs x) ∧
    ∀ H ∈ Hs, ∃ x, P.IsCopy K y x ∧ SuppD ρs x ∧
      ∃ π, Consistent (fun B => (H B).powerset) (P.stateMassOf K x H) π}
noncomputable def cfgO (P : Partition I.T) (O : Sched I) (k : Fin P.len) : Finset (Fin I.n) :=
  (scheduled O).filter fun j => ∃ (i : Fin I.m) (S : ℝ), O j = some (i, S) ∧ P.ExecIn k j S
end CoordBoundaries.Throughput.M2
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
abbrev encRho : List (List ℕ) ↪ List Bool := encList (encList encNat)
abbrev encArc : Arc ↪ List Bool := encPair encNat (encPair encNat (encOption encNat))
abbrev encWArc : WArc ↪ List Bool :=
  encPair encNat (encPair encNat (encPair (encOption encNat) (encPair encNat encNat)))
abbrev encSt : StL ↪ List Bool := encPair (encList encNat) (encPair (encPair encNat encNat) (encList encWArc))
abbrev encPiA : PiA ↪ List Bool :=
  encList (encPair (encPair (encList encNat) (encList (encList encNat))) (encPair encNat encNat))
abbrev encOut : OutL ↪ List Bool :=
  encPair (encList (encList (encPair encNat encNat)))
    (encPair (encList (encList encNat)) (encPair (encList (encList encSt)) encPiA))
abbrev encWitIn : ℕ × ℕ × ℕ × List ℕ × LInst ↪ List Bool :=
  encPair encUnary (encPair encNat (encPair encNat (encPair (encList encNat) encL)))
end CoordBoundaries.Throughput.M2
end


