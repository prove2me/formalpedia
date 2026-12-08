-- Prove2me | Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37
-- name    : DepthOneCSS_Q37
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:05.113127+00:00
-- url     : https://prove2.me/theorems/611a1a4a-4bad-535e-938e-05a75e883758
-- title:
--   The 15-qubit seed, lift:ghz37, uqlc:Fano37, $Q_{37}$ of Table IV, its logicals, layers and partitions
-- statement:
--   Seed: qubits $i=1..15$ labelled by $(i_1,i_2,i_3,i_4)$, $i=i_1+2i_2+4i_3+8i_4$; $S_X$ spanned by $c_\mu=\{i:\mu\cdot i=1\}$, $S_Z=(S_X+\langle\mathbf 1\rangle)^\perp$; lines of $PG(3,2)$; Fano plane $\Pi=\{1..7\}$, cube $O=\{8..15\}$. lift:ghz37: sets $F_i=\{i,14+2i,15+2i\}$ ($i\le7$), $\{i,i+22\}$ ($i\ge8$) (Eq. (B1)), kernel on qubits 16–37 with $K_Z$ spanned by the ZZ checks of the GHZ triples $\{18,22,26\},\{19,24,28\},\{20,23,29\},\{21,25,27\}$ and $K_X=K_Z^\perp$, no twist; uqlc:Fano37 the same with the all-plus kernel. $Q_{37}$: the positive CSS code spanned by the 18 X and 18 Z checks of Table IV (transcribed from the page image). $\bar X=X_{2,3,5,6,7,17,22}$, $\bar Z=Z_{1,8,9,16,17,30,31}$. Layers: the parity layer $\prod_iT(F_i)$, the line layer $\prod\sqrt X(L)$ on $\{1,2,3\},\{16,4,5\},\{17,6,7\}$ and the four GHZ triples, bitwise CNOT between two blocks; their partitions; transversal $T$ on the seed; the cost $\gamma(z)$ of Eq. (B4); the logical generators $\bar S^\dagger$, $\sqrt{\bar X}^\dagger$, CNOT and $\bar T^\dagger$ on $N$ logical qubits.
--
--   **Formalization Note** Encoding notes: qubits are finite types; a set of qubits is its indicator vector in 𝔽₂^qubits; distances are ℕ∞-valued with ∞ for an empty minimum.
-- source:
--   Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Appendix B pp. 19-20 (Eqs. (B1)-(B5)); Table IV p. 22

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_5a.hex_79.Def_DepthOneCSS_Clifford

set_option autoImplicit false

/-!
The 15-qubit Reed–Muller seed, the coupled code lift:ghz37 and the code `Q37` of Table IV
(Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Appendix B, pp. 19-20; Table IV, p. 22).

Qubits carry the paper's labels from one: index `i : Fin n` is qubit `i + 1`. The seed lives on
`Fin 15`, the kernel of lift:ghz37 on `Fin 22` (index `q` is qubit `16 + q`), and the 37-qubit
codes on `Fin 37`.
-/

namespace DepthOneCSS

open Finset Matrix Complex

/-- The point of `PG(3,2)` labelling seed qubit `i + 1 = i₁ + 2 i₂ + 4 i₃ + 8 i₄`:
the vector `(i₁, i₂, i₃, i₄) ∈ 𝔽₂⁴`. -/
def rmLabel (i : Fin 15) : Fin 4 → ZMod 2 := fun j => (((i.val + 1) / 2 ^ j.val) % 2 : ℕ)

/-- `c_μ = {i : μ · i = 1}`. -/
def cMu (μ : Fin 4 → ZMod 2) : BVec (Fin 15) := fun i => μ ⬝ᵥ rmLabel i

/-- The all-ones set `1` of the 15 seed qubits. -/
def allOnes15 : BVec (Fin 15) := fun _ => 1

/-- The 15-qubit quantum Reed–Muller seed `[[15,1,3]]` (Appendix B 1, p. 19): `S_X` spanned by
the sets `c_μ`, `S_Z = (S_X + ⟨1⟩)^⊥`. -/
def qrm15 : CSSCode (Fin 15) :=
  let SX : Submodule (ZMod 2) (BVec (Fin 15)) := Submodule.span (ZMod 2) (Set.range cMu)
  ⟨SX, perp (SX ⊔ Submodule.span (ZMod 2) {allOnes15})⟩

/-- A line of `PG(3,2)`: three distinct points summing to zero (p. 19). -/
def IsRMLine (T : Finset (Fin 15)) : Prop := T.card = 3 ∧ ∑ i ∈ T, rmLabel i = 0

/-- The Fano plane `Π = {1, …, 7}` (points with vanishing last coordinate). -/
def fanoPlane : Finset (Fin 15) := univ.filter fun i => i.val < 7

/-- The cube `O = {8, …, 15}`. -/
def cubeO : Finset (Fin 15) := univ.filter fun i => 7 ≤ i.val

/-- Kernel qubits of lift:ghz37 with the given labels (`16, …, 37`). -/
def klab (l : List ℕ) : BVec (Fin 22) := fun q => if q.val + 16 ∈ l then 1 else 0

/-- The coupling matrix of lift:ghz37, Eq. (B1): `F_i = {i, 14 + 2i, 15 + 2i}` for
`1 ≤ i ≤ 7` and `F_i = {i, i + 22}` for `8 ≤ i ≤ 15`; kernel qubit `q` controls a CNOT onto
seed qubit `i` when `q ∈ F_i`. -/
def ghzM : Matrix (Fin 15) (Fin 22) (ZMod 2) :=
  Matrix.of fun i q =>
    if (i.val + 1 ≤ 7 ∧ (q.val + 16 = 14 + 2 * (i.val + 1) ∨ q.val + 16 = 15 + 2 * (i.val + 1)))
        ∨ (8 ≤ i.val + 1 ∧ q.val + 16 = i.val + 1 + 22) then 1 else 0

/-- The GHZ kernel of lift:ghz37, Eq. (B2): GHZ states on `{18,22,26}`, `{19,24,28}`,
`{20,23,29}`, `{21,25,27}` and `|+⟩` on the other ten kernel qubits; `K_Z` is spanned by the
eight `ZZ` checks of the triples and `K_X = K_Z^⊥`. -/
def ghzKernel : CSSCode (Fin 22) :=
  let KZ : Submodule (ZMod 2) (BVec (Fin 22)) :=
    Submodule.span (ZMod 2)
      {v | v ∈ [klab [18, 22], klab [22, 26], klab [19, 24], klab [24, 28], klab [20, 23],
        klab [23, 29], klab [21, 25], klab [25, 27]]}
  ⟨perp KZ, KZ⟩

/-- The coupled code lift:ghz37 (untwisted), on the qubits `1, …, 37` (seed qubit `i` is qubit
`i`, kernel index `q` is qubit `16 + q`). -/
def ghz37 : CSSCode (Fin 37) :=
  (coupledCode qrm15 ghzKernel ghzM 0).reindex finSumFinEquiv

/-- The all-plus variant uqlc:Fano37: the same sets `F_i`, all-plus kernel (Appendix B 2,
p. 20). -/
def fano37 : CSSCode (Fin 37) :=
  (coupledCode qrm15 (allPlus (Fin 22)) ghzM 0).reindex finSumFinEquiv

/-- The X checks `X1`–`X18` of Table IV (data qubits; the listed CNOT order is irrelevant for
the support). -/
def q37XChecks : List (List ℕ) :=
  [[19, 18], [33, 11], [34, 12], [13, 35], [37, 15], [3, 21, 18, 2], [22, 4, 1, 16],
    [17, 26, 6, 1], [27, 26, 25, 5], [7, 28, 5, 24], [9, 31, 32, 10], [30, 8, 14, 36],
    [7, 23, 21, 20, 22, 29], [9, 31, 25, 24, 36, 14], [34, 15, 5, 6, 8, 33, 19, 17],
    [3, 22, 12, 10, 2, 24, 33, 35], [32, 7, 27, 18, 14, 15, 21, 11],
    [13, 9, 19, 26, 12, 21, 30, 28]]

/-- The Z checks `Z1`–`Z18` of Table IV. -/
def q37ZChecks : List (List ℕ) :=
  [[3, 2], [16, 4], [6, 17], [23, 20], [20, 29], [9, 28, 24, 10], [26, 5, 6, 28],
    [9, 32, 30, 14], [27, 25, 31, 32], [7, 25, 14, 23, 5, 8], [27, 19, 5, 21, 7, 18],
    [7, 16, 25, 24, 27, 22], [27, 22, 26, 21, 1, 2], [31, 11, 14, 8, 33, 10],
    [26, 30, 1, 25, 36, 16], [34, 9, 10, 12, 8, 36], [10, 13, 31, 36, 35, 30],
    [32, 37, 31, 8, 15, 36]]

/-- The code `Q37 = [[37,1,7,8,3]]`: the positive CSS code whose X and Z stabilizer spaces are
spanned by the 18 + 18 checks of Table IV (p. 22). -/
def q37 : CSSCode (Fin 37) :=
  CSSCode.ofChecks (q37XChecks.map lab) (q37ZChecks.map lab)

/-- Logical X support of Eq. (B3): `X̄ = X_{2,3,5,6,7,17,22}`. -/
def q37Xbar : BVec (Fin 37) := lab [2, 3, 5, 6, 7, 17, 22]

/-- Logical Z support of Eq. (B3): `Z̄ = Z_{1,8,9,16,17,30,31}`. -/
def q37Zbar : BVec (Fin 37) := lab [1, 8, 9, 16, 17, 30, 31]

/-- The sets `F_i ⊂ {1, …, 37}` of Eq. (B1) (index `i` is seed qubit `i + 1`). -/
def f37 (i : Fin 15) : Finset (Fin 37) :=
  if i.val + 1 ≤ 7 then labSet [i.val + 1, 14 + 2 * (i.val + 1), 15 + 2 * (i.val + 1)]
  else labSet [i.val + 1, i.val + 1 + 22]

/-- The partition of the 37 qubits into the sets `F_i` (each qubit labelled by its set). -/
def f37Part (k : Fin 37) : Fin 15 :=
  if h : k.val < 15 then ⟨k.val, h⟩
  else if h' : k.val < 29 then ⟨(k.val + 1 - 14) / 2 - 1, by omega⟩
  else ⟨k.val + 1 - 22 - 1, by omega⟩

/-- The seven line triples of the line layer, Eq. (B5) and Eq. (B2): `{1,2,3}`, `{16,4,5}`,
`{17,6,7}`, `{18,22,26}`, `{19,24,28}`, `{20,23,29}`, `{21,25,27}`. -/
def lineTriple : Fin 7 → Finset (Fin 37) :=
  ![labSet [1, 2, 3], labSet [16, 4, 5], labSet [17, 6, 7], labSet [18, 22, 26],
    labSet [19, 24, 28], labSet [20, 23, 29], labSet [21, 25, 27]]

/-- The Fano line (seed support) of each line triple: `{1,2,3}`, `{1,4,5}`, `{1,6,7}`,
`{2,4,6}`, `{2,5,7}`, `{3,4,7}`, `{3,5,6}`. -/
def lineSeed : Fin 7 → Finset (Fin 15) :=
  ![labSet [1, 2, 3], labSet [1, 4, 5], labSet [1, 6, 7], labSet [2, 4, 6], labSet [2, 5, 7],
    labSet [3, 4, 7], labSet [3, 5, 6]]

/-- The partition of the line layer: the seven line triples and 16 idle singletons. -/
noncomputable def linePart (k : Fin 37) : Fin 7 ⊕ Fin 37 :=
  open Classical in if h : ∃ j, k ∈ lineTriple j then Sum.inl h.choose else Sum.inr k

/-- The parity layer `∏_{i=1}^{15} T(F_i)` of `Q37` (Sec. V, p. 10). -/
noncomputable def q37ParityLayer : Op (Fin 37) :=
  ((List.finRange 15).map fun i => tParity (f37 i)).prod

/-- The line layer `∏_L √X(L)` on the seven line triples (Eq. (B5)). -/
noncomputable def q37LineLayer : Op (Fin 37) :=
  ((List.finRange 7).map fun j => sqrtXParity (lineTriple j)).prod

/-- Bitwise CNOT between two blocks, block 1 controlling block 2:
`|x, y⟩ ↦ |x, y + x⟩`. -/
def bitwiseCNOT {ι : Type*} [Fintype ι] [DecidableEq ι] : Op (ι ⊕ ι) :=
  permOp fun v => joinVec (fun i => v (Sum.inl i)) (fun i => v (Sum.inr i) + v (Sum.inl i))

/-- The parts of bitwise CNOT: the pairs of corresponding qubits of the two blocks. -/
def blockPairPart {ι : Type*} : ι ⊕ ι → ι := Sum.elim id id

/-- `T_i = diag(1, e^{iπ/4})` on qubit `i`. -/
noncomputable def tGateOn {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : Op ι :=
  Matrix.diagonal fun x => if x i = 1 then Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) else 1

/-- Transversal `T = ∏_i T_i` on the 15-qubit seed. -/
noncomputable def transversalT15 : Op (Fin 15) :=
  ((List.finRange 15).map fun i => tGateOn i).prod

/-- The generators on `N` logical qubits from the Clifford layers of `Q37`: `S̄†` (the square of
the parity layer) and `√X̄†` on any qubit, and `CNOT` between any two distinct qubits. -/
def q37CliffordGens (N : ℕ) : Set (UGroup (Fin N)) :=
  {U | (∃ j, (U : Op (Fin N)) = onQubit j sDagGate) ∨ (∃ j, (U : Op (Fin N)) = onQubit j sqrtXDagGate) ∨
    ∃ j k, j ≠ k ∧ (U : Op (Fin N)) = cnotGate j k}

/-- The non-Clifford generator `T̄†` on any of `N` logical qubits. -/
def q37TGens (N : ℕ) : Set (UGroup (Fin N)) :=
  {U | ∃ j, (U : Op (Fin N)) = onQubit j tDagGate}

/-- The cost `γ(z)` of Eq. (B4): `|z ∩ Π| + 2·1_{1 ∈ z} + 2|z ∩ O| + ∑ (|z ∩ L| mod 2)` over the
Fano lines `L` not through point `1` (`{2,4,6}`, `{2,5,7}`, `{3,4,7}`, `{3,5,6}`). -/
def gammaCost (z : BVec (Fin 15)) : ℕ :=
  (fanoPlane.filter fun i => z i = 1).card + 2 * (if z 0 = 1 then 1 else 0) +
    2 * (cubeO.filter fun i => z i = 1).card +
    ∑ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), ((lineSeed j).filter fun i => z i = 1).card % 2

end DepthOneCSS


