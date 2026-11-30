-- Prove2me | Definitions.hex_da.hex_71.Def_MetricMSO_CompiledModel
-- name    : MetricMSO_CompiledModel
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:22:31.944779+00:00
-- url     : https://prove2.me/theorems/da713a92-36d6-4378-aef6-d239c00f5dd9
-- title:
--   Explicit weighted binary marking models of CMSO solution families
-- statement:
--   The binary model consists of a tree of independently markable leaves, deterministic transition tables, signed leaf weights, output coordinate keys and acceptance bits. Presents requires a bijection of accepted markings with the graph solutions, reconstruction of the exact assignment word and preservation of signed objectives for tasks which read weights.
-- source:
--   Auxiliary constructions for Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Theorem 2.8, pp. 16-17.

import Mathlib
import Definitions.hex_24.hex_ea.Def_MetricMSO_CorrectAnswer
import Definitions.hex_73.hex_a6.Def_BinaryTreeAutomata_WeightedMarkings
import Definitions.hex_f1.hex_1f.Def_BinaryTreeAutomata_Optimum

namespace MetricMSO
open BinaryTreeAutomata
open ExponomialAssortment.FPTAS (encodeNat encodeInt)

namespace Compiled

/-- One independent binary decision. The secondary key records output coordinates. -/
structure Leaf where
  off : ℕ
  on : ℕ
  weight : ℤ
  key : ℕ

abbrev Rows := List (List ℕ)

structure Model where
  maxState : ℕ
  tree : Term Leaf Rows
  final : List Bool
  witnessLength : ℕ

def Model.automaton (p : Model) : Automaton (Leaf × Bool) Rows where
  State := Fin (p.maxState+1)
  decState := inferInstance
  states := List.finRange _
  complete := by simp
  atLeaf x := ⟨(if x.2 then x.1.on else x.1.off) % _, Nat.mod_lt _ (Nat.succ_pos _)⟩
  atNode tab x y := ⟨(((tab[y.val]?).getD [])[x.val]?).getD 0 % _, Nat.mod_lt _ (Nat.succ_pos _)⟩
  accept q := (p.final[q.val]?).getD false

def Model.accepted (p : Model) : Finset p.tree.Marking :=
  Finset.univ.filter fun z => p.automaton.accept (p.automaton.eval (p.tree.marked z))

def objective (maximize : Bool) (x : ℤ) : ℤ := if maximize then -x else x

def leafScores (maximize : Bool) (l : Leaf) (b : Bool) : ℤ × ℕ :=
  if b then (objective maximize l.weight,l.key) else (0,0)

def Model.count (p : Model) : ℕ := p.automaton.weightedTotal (fun _ _ => 1) p.tree

def Model.stats (p : Model) (maximize : Bool) : Optimum :=
  p.automaton.weightedTotal (fun a b =>
    Optimum.value (leafScores maximize a b).1 1 (leafScores maximize a b).2) p.tree

def keyWord (n k : ℕ) : List Bool := List.ofFn fun i : Fin n => k.testBit i.val

def optimumWord (p : Model) (maximize countOnly : Bool) : List Bool :=
  match p.stats maximize with
  | .impossible => if countOnly then encodeNat 0 else [false]
  | .value c n k => if countOnly then encodeNat n else
      true :: (encodeInt (objective maximize c) ++ keyWord p.witnessLength k)

def Model.answer (p : Model) : Task → List Bool
  | .decide => [decide (0 < p.count)]
  | .count => encodeNat p.count
  | .minimize => optimumWord p false false
  | .maximize => optimumWord p true false
  | .countMin => optimumWord p false true
  | .countMax => optimumWord p true true

/-- Correct representation of the solution family; weighted tasks also preserve the primary
objective. Decoding the secondary key gives the original public assignment word. -/
def Presents (p : Model) (task : Task) (I : Instance) (φ : Formula) (rV rE : ℕ)
    (w : Weights I rV rE) : Prop :=
  ∃ e : ↥p.accepted ≃ ↥(Sol I φ rV rE),
    (∀ z, keyWord p.witnessLength (p.tree.scores (leafScores false) z.val).2 =
      encodeAssignment (e z).val) ∧
    (task.weighted = true → ∀ z, (p.tree.scores (leafScores false) z.val).1 = weight w (e z).val)

private def unary (n : ℕ) := List.replicate n true ++ [false]

private def encodeRows (rows : Rows) :=
  encodeNat rows.length ++ rows.flatMap (fun r => encodeNat r.length ++ r.flatMap encodeNat)

def encodeTerm : Term Leaf Rows → List Bool
  | .leaf l => false :: (encodeNat l.off ++ encodeNat l.on ++ encodeInt l.weight ++ encodeNat l.key)
  | .node tab l r => true :: (encodeRows tab ++ encodeTerm l ++ encodeTerm r)

/-- The state and output-coordinate bounds are written in unary. Each transition and weight
is present explicitly, and the tree encoding contains no evaluated states. -/
def Model.encode (p : Model) (task : Task) : List Bool :=
  encodeNat task.index ++ unary p.maxState ++ unary p.witnessLength ++
    encodeNat p.final.length ++ p.final ++ encodeTerm p.tree

end Compiled
end MetricMSO


