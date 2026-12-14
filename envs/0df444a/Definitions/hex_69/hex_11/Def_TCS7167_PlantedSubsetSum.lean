-- Prove2me | Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum
-- name    : TCS7167_PlantedSubsetSum
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T06:41:23.063479+00:00
-- url     : https://prove2.me/theorems/69119bdb-5adf-553a-8adf-d977816ce807
-- title:
--   All-length encoding and recovery game for planted modular subset sum
-- statement:
--   For a uniform word of length $N$, use the largest $k$ for which $k^2$ selector bits and $k^2$ weights of width $k^2+k$ fit. The remaining bits are padding. Publish a length tag, the weights, and the modular subset sum. In the recovery game the selector and the weights are independent and uniform. The sampler must recover the original selector. The bundle also specifies the open uniform planted-recovery conjecture.
-- source:
--   R. Impagliazzo and M. Naor, Efficient Cryptographic Schemes Provably as Secure as Subset Sum, §1.1, Definition 1.1 and Proposition 1.1(1), pp. 3–5 of https://www.wisdom.weizmann.ac.il/~naor/PAPERS/subset.pdf#page=4. The all-length encoding, k²+k bit schedule, and Atlas recovery game are specializations for TCS-7167. The paper treats hardness as an assumption.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Find

namespace TCS7167PackedSubsetSum
open Atlas500.B

def value {n : ℕ} {R : Type} [AddCommGroup R] (a : Fin n → R) (x : Cube n) : R :=
  ∑ i, if x i then a i else 0

def items (k : ℕ) := k^2
def width (k : ℕ) := items k + k
def budget (k : ℕ) := items k + items k * width k
def level (N : ℕ) := Nat.findGreatest (fun k => budget k ≤ N) N

private theorem fits (N : ℕ) : budget (level N) ≤ N :=
  Nat.findGreatest_spec (P := fun k => budget k ≤ N) (Nat.zero_le N) (by simp [budget, items, width])

abbrev Residue (k : ℕ) := ZMod (2^(width k))
abbrev Weights (k : ℕ) := Fin (items k) → Residue k
abbrev Plant (k : ℕ) := Cube (items k)

def split (p q : ℕ) : Cube (p+q) ≃ Cube p × Cube q :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

noncomputable def residueBits (k : ℕ) : Cube (width k) ≃ Residue k :=
  ((Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv).trans
    (ZMod.finEquiv _).toEquiv

noncomputable def weightBits (k : ℕ) : Cube (items k * width k) ≃ Weights k :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight fun _ => residueBits k)

noncomputable def layout (N : ℕ) :
    Cube N ≃ (Weights (level N) × Plant (level N)) × Cube (N-budget (level N)) :=
  let k := level N
  let castBits := Equiv.arrowCongr (finCongr (Nat.add_sub_of_le (fits N)).symm) (Equiv.refl Bool)
  castBits.trans ((split (budget k) (N-budget k)).trans
    (Equiv.prodCongr (((split (items k) (items k * width k)).trans (Equiv.prodComm _ _)).trans (Equiv.prodCongr (weightBits k) (Equiv.refl _)))
      (Equiv.refl _)))

def tag (N : ℕ) (payload : Word) : Word := List.replicate N true ++ false :: payload

noncomputable def publicBits (k : ℕ) :
    Cube (items k * width k + width k) ≃ Weights k × Residue k :=
  (split _ _).trans (Equiv.prodCongr (weightBits k) (residueBits k))

noncomputable def output (N : ℕ) (a : Weights (level N)) (t : Residue (level N)) : Word :=
  tag N (List.ofFn ((publicBits (level N)).symm (a,t)))

noncomputable def candidate (w : Word) : Word :=
  let ax := ((layout w.length) w.get).1
  output w.length ax.1 (value ax.1 ax.2)


/-- Read the claimed plant from the first n bits of a reply. Missing bits
are interpreted as false, so every possible reply has a defined meaning. -/
def guess (N : ℕ) (w : Word) : Plant (level N) := fun i => w[i.val]?.getD false

noncomputable def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

/-- Sample public weights and a plant independently. The recovery algorithm
gets exactly the framed challenge and the empty advice of the Atlas game. -/
noncomputable def recovery (S : Sampler Word Word) (N : ℕ) : ℝ :=
  avg fun x : Plant (level N) => avg fun a : Weights (level N) =>
    mean S id (tuple [unary N, output N a (value a x), []]) fun z => indicator (guess N z = x)

def PlantedHard : Prop :=
  ∀ S : Sampler Word Word, fastSampler id id S → negligible (recovery S)

end TCS7167PackedSubsetSum


