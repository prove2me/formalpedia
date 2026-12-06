-- Prove2me | Definitions.hex_28.hex_9f.Def_SscInputs
-- name    : SscInputs
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:21.719047+00:00
-- url     : https://prove2.me/theorems/289f5451-f5b9-530e-8fa6-5f288b9c8186
-- title:
--   Set cover and directed Hamiltonian cycle inputs and answers
-- statement:
--   The two problems use self-delimiting dimensions and incidence or adjacency bits. The output predicates specify the optimum cover size (including infinity) and the Hamiltonian cycle decision bit.

import Definitions.hex_9e.hex_cb.Def_SscFamilies
import Definitions.hex_cd.hex_b0.Def_SscMachines
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Basic

namespace Ssc

def bit (b : Bool) : Symbol := if b then .one else .zero

def unary (n : ℕ) : List Symbol := List.replicate n .one ++ [.sep]

/-- Self-delimiting dimensions followed by the incidence matrix in row-major order. -/
def encodeCover {n m : ℕ} (k : ℕ) (sets : Fin m → Finset (Fin n)) : List Symbol :=
  unary n ++ unary m ++ unary k ++
    (List.finRange m).flatMap (fun i => (List.finRange n).map (fun u => bit (decide (u ∈ sets i))))

/-- The empty word represents infinity. A leading one followed by r zeros represents the value r. -/
def coverAnswer {n m : ℕ} (sets : Fin m → Finset (Fin n)) (bits : List Bool) : Prop :=
  (bits = [] ∧ ∀ S, covered sets S ≠ Finset.univ) ∨
  (∃ S : Finset (Fin m), covered sets S = Finset.univ ∧
    bits = true :: List.replicate S.card false ∧
    ∀ T, covered sets T = Finset.univ → S.card ≤ T.card)

abbrev Arcs (n : ℕ) := Finset (Fin n × Fin n)

def encodeDigraph {n : ℕ} (edges : Arcs n) : List Symbol :=
  unary n ++ (List.finRange n).flatMap (fun u =>
    (List.finRange n).map (fun v => bit (decide ((u,v) ∈ edges))))

def pathAlong {n : ℕ} (edges : Arcs (n+1)) (order : Equiv.Perm (Fin (n+1))) : Prop :=
  ∀ i : Fin n, (order i.castSucc, order i.succ) ∈ edges

/-- A Hamiltonian cycle is a permutation whose consecutive pairs and closing arc are edges. -/
def Hamiltonian : {n : ℕ} → Arcs n → Prop
  | 0, _ => False
  | n+1, edges => ∃ order : Equiv.Perm (Fin (n+1)),
      pathAlong edges order ∧ (order (Fin.last n), order 0) ∈ edges

def hamAnswer {n : ℕ} (edges : Arcs n) (bits : List Bool) : Prop :=
  (bits = [true] ∧ Hamiltonian edges) ∨ (bits = [false] ∧ ¬ Hamiltonian edges)

noncomputable def epsilon (k n : ℕ) : ℝ := k / Real.sqrt (Real.logb 2 n)

noncomputable def coverExponent (k n : ℕ) : ℝ :=
  epsilon k n * Real.logb 2 (1 / epsilon k n) * n

noncomputable def hamExponent (n : ℕ) : ℝ :=
  n * (Real.logb 2 (Real.logb 2 n)) ^ 2 / Real.sqrt (Real.logb 2 n)

end Ssc


