-- Prove2me | Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
-- name    : ConstOverheadCompile_Main_Supplement_AppendixModels
-- status  : Definition
-- author  : @Robin Kothari
-- created : 2026-12-06T20:25:57.952979+00:00
-- url     : https://prove2.me/theorems/d0b4164f-a78c-553c-8f49-f4c30eb4fde1
-- title:
--   Appendix C — multiselection, gap-tree encoding, and the heralded sampler
-- statement:
--   The classical gates form a topologically ordered Boolean circuit with multiple outputs and shared wires. We reuse the published circuit model from WitnessIsolation.AffineCollapse and compute depth along input-to-output paths. Multiselection inputs contain $n$ data bits followed by $m$ binary indices of width $\lceil\log_2 n\rceil$.
--
--   For the tree, prepend the sentinel one, enumerate consecutive one leaves, and assign each eligible gap to their least common ancestor. The output visits heights from leaves to root and nodes from left to right. A node at height $h$ occupies $h$ bits.
--
--   For sampling, $\eta_K$ is the exact rational probability in Eq. (94) that $K$ independent geometric draws finish within $8K$ attempts. The output carries a success flag and a binary value.
-- source:
--   Zhang, Tan, Kothari, Gosset and Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/397.pdf Appendix C.1, pp. 18–20, Eqs. (73), (75)–(78), and Appendix C.2, p. 23, Eqs. (93)–(94).

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_c5.hex_08.Def_WitnessIsolation_AffineCollapse_circuits

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms
namespace AppendixModels

/-- The published Boolean circuit model has ordered outputs and a shared, topologically
ordered list of gates over constants, NOT, AND and OR. Depth counts gates on an input-output path. -/
abbrev BoolCircuit := WitnessIsolation.AffineCollapse.Circuit

def circuitDepth {n m : ℕ} (c : BoolCircuit n m) : ℕ :=
  let depths := c.gates.foldl (fun ds g =>
    ds ++ [1 + (g.refs.map (fun j => ds.getD j 0)).foldl max 0]) (List.replicate n 0)
  Finset.univ.sup fun j : Fin m => depths.getD (c.outputs j) 0

/-- Eq. (75). Each zero-based query occupies ceil(log₂ n) bits, most significant first. -/
def selectInput {n m : ℕ} (x : Qubits n) (i : Fin m → Fin n) :
    Qubits (n + m * Nat.clog 2 n) :=
  let queryBits := (List.ofFn fun j : Fin m => List.ofFn (natToBits (Nat.clog 2 n) (i j).val)).flatten
  fun k => (List.ofFn x ++ queryBits).getD k.val false

/-- Positions of the one leaves in Eq. (73), including the leading sentinel at position zero.
The right-hand padding of the full binary tree does not add any one leaves. -/
def oneLeaves {M : ℕ} (s : Qubits M) : List ℕ :=
  0 :: (List.ofFn fun i : Fin M => if s i then some (i.val + 1) else none).filterMap id

/-- Eq. (76). The LCA of two consecutive one leaves is the node containing both positions
whose two child intervals separate them. Only the first k gaps of length at most n contribute. -/
def nodeGap {M : ℕ} (s : Qubits M) (k n h t : ℕ) : ℕ :=
  let leaves := oneLeaves s
  let gaps := (leaves.zip (leaves.drop 1)).take k
  let pair := gaps.find? (fun xy => decide (0 < h ∧
    xy.1 / 2 ^ h = t ∧ xy.2 / 2 ^ h = t ∧
    xy.1 / 2 ^ (h - 1) ≠ xy.2 / 2 ^ (h - 1) ∧ xy.2 - xy.1 ≤ n))
  match pair with
  | none => 0
  | some (x, y) => y - x

/-- Fix the order permitted on p. 19. Visit heights from leaves to root and nodes from
left to right at each height. The field of a node at height h has exactly h bits. -/
def treeFields (M : ℕ) (field : ℕ → ℕ → ℕ) : List Bool :=
  let R := Nat.clog 2 (M + 1)
  (List.range (R + 1)).flatMap fun h =>
    (List.range (2 ^ (R - h))).flatMap fun t => List.ofFn (natToBits h (field h t))

def treeWidth (M : ℕ) : ℕ := (treeFields M (fun _ _ => 0)).length

def gapTree {M : ℕ} (s : Qubits M) (k n : ℕ) : Qubits (treeWidth M) :=
  fun i => (treeFields M (nodeGap s k n)).getD i.val false

/-- Eqs. (93)-(94). The first draw has modulus 3, and subsequent moduli are 2 through K.
All acceptance probabilities and the resulting timeout probability are exact rationals. -/
def drawProb {K : ℕ} (i : Fin K) : ℚ :=
  if i.val = 0 then 3 / 4 else
    ((i.val + 1 : ℕ) : ℚ) / (2 : ℚ) ^ Nat.clog 2 (i.val + 1)

def samplerEta (K : ℕ) : ℚ :=
  ∑ f : Fin K → Fin (8 * K + 1),
    if K + (∑ i : Fin K, (f i).val) ≤ 8 * K then
      ∏ i : Fin K, drawProb i * (1 - drawProb i) ^ (f i).val
    else 0

/-- The value bits after the sampler's single success flag. -/
def sampleValue (K : ℕ) (bits : Qubits (1 + Nat.clog 2 (K + 1))) : ℕ :=
  bitsToNat (fun i : Fin (Nat.clog 2 (K + 1)) => bits (Fin.natAdd 1 i))

/-- A success flag followed by the big-endian value. An unset flag or an out-of-range
value decodes as failure. Thus the events some 0, ..., some K and none partition the sample space. -/
def sampleOutput (K : ℕ) (bits : Qubits (1 + Nat.clog 2 (K + 1))) : Option (Fin (K + 1)) :=
  let v := sampleValue K bits
  if bits 0 then if hv : v < K + 1 then some ⟨v, hv⟩ else none else none

end AppendixModels
end ConstOverheadCompile.Main.Supplement


