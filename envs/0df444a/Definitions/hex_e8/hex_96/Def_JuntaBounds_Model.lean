-- Prove2me | Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
-- name    : JuntaBounds_Model
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-12T23:33:54.916994+00:00
-- url     : https://prove2.me/theorems/e89604c1-22d9-517d-9245-4cc94d81df86
-- title:
--   Known-size supports, intersection tests and adversary witnesses
-- statement:
--   The LTF library supplies the $k$-subsets of $[n]$, intersection counts, diagonal cost and circuit model. EXACT accepts precisely layer $\ell$. Dual feasibility means positive semidefinite query matrices whose entries sum to one on queries distinguishing each distinct pair. Intersection freedom fixes the query and retains only two counts. A lower witness is a real symmetric zero-diagonal matrix with every distinguishing mask of Euclidean operator norm at most one. Its unmasked norm bounds the certified value. The layer mass is the fraction of accepting supports. The weighted Krawtchouk row uses the binomial normalization of Eq. (2).
--
--   The threshold oracle XORs the bit for overlap strictly below $\ell$, following the LTF majority convention. A free answer flip recovers the paper’s bit. A fixed circuit starts at zero and must output the entire characteristic vector on designated wires with probability at least $2/3$ for every support. We count oracle calls, including controlled and inverse calls. The two rate functions use natural logarithms and real arithmetic.
-- source:
--   An Intersection-Free Dual Adversary Upper Bound for Learning EXACTℓ Juntas (exact_proof-8.pdf) §1, A Tight Adversary Lower Bound for Learning EXACTℓ Junta (exact_proof-9.pdf) §§1–3, Tight Quantum Query Bounds for Learning Threshold Juntas of Known Size (November 2026) §§1, 4, 8

import Mathlib
import Definitions.hex_9a.hex_84.Def_QuantumLTF_Majority_AdversaryModel
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit

namespace JuntaBounds
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n k : ℕ}

def exactRate (k l : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt l) + Real.sqrt ((k:ℝ) / l)

def thresholdRate (k l : ℕ) : ℝ :=
  Real.log ((k:ℝ)+1) + (k:ℝ) / Real.sqrt ((l:ℝ) * ((k:ℝ)-l+1))

abbrev Family (n k : ℕ) :=
  Qubits n → Matrix (ExactSupports n k) (ExactSupports n k) ℝ

def exactAnswer (l : ℕ) (A : ExactSupports n k) (S : Qubits n) : Bool :=
  decide ((intersectionIndex A S).val = l)

def intersectionFree (X : Family n k) : Prop :=
  ∀ S A B A' B', intersectionIndex A S = intersectionIndex A' S →
    intersectionIndex B S = intersectionIndex B' S → X S A B = X S A' B'

def feasible (l : ℕ) (X : Family n k) : Prop :=
  (∀ S, (X S).PosSemidef) ∧ ∀ A B, A ≠ B →
    ∑ S, (if exactAnswer l A S ≠ exactAnswer l B S then X S A B else 0) = 1

def certifies {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → Qubits n → Bool) (v : ℝ) : Prop :=
  ∃ G : Matrix ι ι ℝ, G.IsSymm ∧ (∀ i, G i i = 0) ∧ v ≤ ‖G‖ ∧
    ∀ S : Qubits n, ‖(Matrix.of fun i j => if f i S ≠ f j S then G i j else 0 :
      Matrix ι ι ℝ)‖ ≤ 1

def thresholdBit (l : ℕ) (A : Finset (Fin n)) (x : Qubits n) : Bool :=
  decide ((A.filter fun i => x i).card < l)

def thresholdOracle (l : ℕ) (A : Finset (Fin n)) :
    Matrix (Qubits (n+1)) (Qubits (n+1)) ℂ :=
  Matrix.of fun y z =>
    if (∀ i : Fin n, y i.castSucc = z i.castSucc) ∧
        y (Fin.last n) = xor (z (Fin.last n)) (thresholdBit l A fun i => z i.castSucc)
    then 1 else 0

def learns (n k l T : ℕ) : Prop :=
  ∃ (m : ℕ) (U : OracleCircuit gates12 (fun _ : Fin 1 => n+1) m) (out : Fin n ↪ Fin m),
    U.queryCount 0 = T ∧ ∀ A : Finset (Fin n), A.card = k →
      2/3 ≤ probEvent (act (U.unitary fun _ => thresholdOracle l A) (zeroKet m))
        (fun z => ∀ i, z (out i) = decide (i ∈ A))

def layerMass (n k l : ℕ) (S : Qubits n) : ℝ :=
  (Fintype.card {A : ExactSupports n k // exactAnswer l A S = true} : ℝ) /
    Fintype.card (ExactSupports n k)

def rowEntry (k l t : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt ((k.choose l : ℝ) / k.choose t) *
    ∑ i ∈ Finset.range (t+1), (-1:ℝ)^i * l.choose i * (k-l).choose (t-i) *
      (Real.sqrt p : ℝ)^((l:ℤ)+t-2*i) *
      (Real.sqrt (1-p) : ℝ)^((k:ℤ)-l-t+2*i)

def overlap (k l : ℕ) (a b : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (k+1),
    |rowEntry k l t (Real.sin a ^ 2) * rowEntry k l t (Real.sin b ^ 2)|
end
end JuntaBounds


