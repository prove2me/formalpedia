-- Prove2me | Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
-- name    : IntrinsicCutCost_Stabilizer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:30.006637+00:00
-- url     : https://prove2.me/theorems/8be09e73-ebc0-5e4c-8c5e-a1dd28ee3d5e
-- title:
--   Binary stabilizer spaces, intrinsic cut cost $\chi_U(S)$, signed Pauli check lists and syndrome projectors
-- statement:
--   Data qubits are labelled by a finite set $Q$, $n=|Q|$. Modulo phase a Pauli operator is a binary vector $v\in\mathbb F_2^{2n}$ with an X bit and a Z bit at every qubit; the **symplectic product** is $\langle(x,z),(x',z')\rangle=x\cdot z'+z\cdot x'$, and the **support** of $v$ is the set of qubits where its pair $(x_q,z_q)$ is nonzero. For a subspace $S\subseteq\mathbb F_2^{2n}$ and $U\subseteq Q$, $S_U$ is the subspace of vectors of $S$ supported in $U$, and the **intrinsic cut cost** is
--
--   $$
--   \chi_U(S)=\dim S-\dim S_U-\dim S_{U^c}\qquad(\text{eq. }(3.1)).
--   $$
--
--   A **check list** is a list of signed Hermitian Pauli operators $P_j=(-1)^{\sigma_j}P(b_j)$, $j=1,\dots,r$, where $P(v)=\bigotimes_q P_q$ with $P_q\in\{I,X,Y,Z\}$ given by $(v_{q,X},v_{q,Z})$. Its binary space is $S=\operatorname{span}\{b_j\}$; it is commuting when $\langle b_i,b_j\rangle=0$, independent when the $b_j$ are linearly independent, and valid (its signed group does not contain $-I$) when the common $+1$ eigenspace is nonzero. The syndrome projector of $s\in\mathbb F_2^r$ is
--
--   $$
--   \Pi_s=\prod_{j=1}^r\frac{I+(-1)^{s_j}P_j}{2}\qquad(\text{eq. }(2.1)).
--   $$
--
--   For an independent commuting list, $k=n-\dim S$, the maximally mixed code state is $\omega=\Pi_0/2^k$, the **distance** is the minimum weight of a Pauli that preserves the code space but does not act as a scalar on it ($\infty$ if there is none), and erasure of $U$ is **correctable** when every code state has the same reduced state on $U$. The module also defines CSS lists, weight and incidence bounds, the contracted Tanner graph (two qubits adjacent when some listed check acts on both), edge-boundary counts, the restricted form $\omega(v,w)=\langle v_U,w_U\rangle$ and its rank, operators $A\otimes B$ split across a cut, and the two-qubit code $\langle XX,ZZ\rangle$.
--
--   These objects carry the stabilizer side of every statement of the mission; $\chi_U$ is defined from the space $S$, never from a chosen list of checks.
--
--   **Formalization Note** $\chi_U(S)$ is a natural number; since $S_U$ and $S_{U^c}$ are subspaces of $S$ meeting only in $0$, the subtraction never truncates. Commutation is a separate predicate rather than a field, so lists given by explicit formulas (gross code, annulus) can be stated before their commutation is proved.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Section 2.1, pp. 11-12, eq. (2.1); eq. (3.1), p. 14; Definition A.1, p. 34; Lemma 3.3 (correctability), p. 15; Section 5 (contracted Tanner graph), p. 23; Lemma B.1 (form ω), p. 43

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum

/-!
Binary symplectic stabilizer spaces, the intrinsic cut cost, and signed Pauli check lists
(Chu, arXiv:2609.39705v2, Section 2.1, p. 11-12; eq. (3.1), p. 14; Definition A.1, p. 34).

Data qubits are labelled by a finite type `D`.  A Pauli operator modulo phase is a binary vector
`v : D × Fin 2 → 𝔽₂`; `v (q, 0)` is its X bit and `v (q, 1)` its Z bit at qubit `q`.
-/

noncomputable section

namespace IntrinsicCutCost

open Matrix ComplexOrder

/-- Binary symplectic vectors `𝔽₂^{2n}` on the data qubits `D`: `v (q, 0)` is the X bit and
`v (q, 1)` the Z bit at qubit `q`. -/
abbrev BinVec (D : Type*) := D × Fin 2 → ZMod 2

/-- The symplectic product `⟨(x, z), (x', z')⟩ = x · z' + z · x'` over `𝔽₂`. -/
def symp {D : Type*} [Fintype D] (v w : BinVec D) : ZMod 2 :=
  ∑ q, (v (q, 0) * w (q, 1) + v (q, 1) * w (q, 0))

/-- The support of a binary Pauli vector: the qubits where its `(x, z)` pair is nonzero. -/
def bsupp {D : Type*} [Fintype D] [DecidableEq D] (v : BinVec D) : Finset D :=
  Finset.univ.filter fun q => v (q, 0) ≠ 0 ∨ v (q, 1) ≠ 0

/-- The subspace `S_U` of a binary space `S` of vectors supported entirely in `U`. -/
def supportedIn {D : Type*} (S : Submodule (ZMod 2) (BinVec D)) (U : Set D) :
    Submodule (ZMod 2) (BinVec D) :=
  S ⊓ { carrier := {v | ∀ q, q ∉ U → ∀ i, v (q, i) = 0}
        add_mem' := by
          intro a b ha hb q hq i
          simp [ha q hq i, hb q hq i]
        zero_mem' := by intro q _ i; rfl
        smul_mem' := by
          intro c a ha q hq i
          simp [ha q hq i] }

/-- The intrinsic cut cost `χ_U(S) = dim S − dim S_U − dim S_{Uᶜ}` (eq. (3.1), p. 14).
Since `S_U` and `S_{Uᶜ}` are subspaces of `S` with zero intersection, the natural-number
subtraction never truncates. -/
noncomputable def chi {D : Type*} (S : Submodule (ZMod 2) (BinVec D)) (U : Set D) : ℕ :=
  Module.finrank (ZMod 2) S - Module.finrank (ZMod 2) (supportedIn S U)
    - Module.finrank (ZMod 2) (supportedIn S Uᶜ)

/-- A binary Pauli vector crosses the cut `U | Uᶜ`: its support meets both `U` and `Uᶜ`. -/
def Crosses {D : Type*} [Fintype D] [DecidableEq D] (U : Set D) (v : BinVec D) : Prop :=
  (∃ q ∈ bsupp v, q ∈ U) ∧ (∃ q ∈ bsupp v, q ∉ U)

/-- A binary stabilizer space: a subspace of `𝔽₂^{2n}` on which the symplectic form vanishes
(the binary image of a commuting Pauli group). -/
def IsIsotropic {D : Type*} [Fintype D] (S : Submodule (ZMod 2) (BinVec D)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, symp v w = 0

/-- The Hermitian Pauli operator `P(v) = ⊗_q P_q` with `P_q ∈ {I, X, Y, Z}` given by the bits
`(v (q,0), v (q,1))`, as a matrix on the computational basis `D → Fin 2`. -/
def pauliOp {D : Type*} [Fintype D] (v : BinVec D) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun a b => ∏ q, pauli1 (v (q, 0)) (v (q, 1)) (a q) (b q)

/-- A list of signed Hermitian Pauli checks `P_j = (−1)^{σ_j} P(b_j)` on the data qubits `D`
(the list may be redundant; commutation is the separate predicate `Commuting`). -/
structure PauliList (D : Type*) [Fintype D] where
  /-- Number of listed checks. -/
  r : ℕ
  /-- Binary (X, Z) image of the `j`-th check. -/
  bin : Fin r → BinVec D
  /-- Sign bit: the `j`-th check is `(−1)^{sign j} P(bin j)`. -/
  sign : Fin r → ZMod 2

namespace PauliList

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The checks commute pairwise. -/
def Commuting (C : PauliList D) : Prop := ∀ i j, symp (C.bin i) (C.bin j) = 0

/-- The binary stabilizer space `S` spanned by the checks. -/
def space (C : PauliList D) : Submodule (ZMod 2) (BinVec D) :=
  Submodule.span (ZMod 2) (Set.range C.bin)

/-- The signed check operator `P_j = (−1)^{σ_j} P(b_j)`. -/
def check (C : PauliList D) (j : Fin C.r) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  (if C.sign j = 1 then (-1 : ℂ) else 1) • pauliOp (C.bin j)

/-- The joint eigenspace projector `Π_s = ∏_j (I + (−1)^{s_j} P_j)/2` (eq. (2.1), p. 12)
for a syndrome `s ∈ 𝔽₂^r`. -/
noncomputable def proj (C : PauliList D) (s : Fin C.r → ZMod 2) :
    Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  (List.ofFn fun j : Fin C.r =>
    (1 / 2 : ℂ) • (1 + (if s j = 1 then (-1 : ℂ) else 1) • C.check j)).prod

/-- The checks are independent generators (their binary images are linearly independent). -/
def Indep (C : PauliList D) : Prop := LinearIndependent (ZMod 2) C.bin

/-- The signed group does not contain `−I`, i.e. the common `+1` eigenspace is nonzero. -/
def Valid (C : PauliList D) : Prop := C.proj 0 ≠ 0

/-- Number of logical qubits `k = n − dim S`. -/
noncomputable def k (C : PauliList D) : ℕ := Fintype.card D - Module.finrank (ZMod 2) C.space

/-- The maximally mixed code state `ω = Π_0 / 2^k` (p. 15). -/
noncomputable def omega (C : PauliList D) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  ((2 : ℂ) ^ C.k)⁻¹ • C.proj 0

/-- A Pauli `P(v)` is a nontrivial logical operator: it preserves the code space
(`P Π₀ = Π₀ P Π₀`) but does not act as a scalar within it. -/
def IsLogical (C : PauliList D) (v : BinVec D) : Prop :=
  pauliOp v * C.proj 0 = C.proj 0 * pauliOp v * C.proj 0 ∧
    ¬ ∃ c : ℂ, C.proj 0 * pauliOp v * C.proj 0 = c • C.proj 0

/-- The code distance: the minimum weight of a Pauli that preserves the code space but does not
act as a scalar within it (p. 11), `⊤` when no such Pauli exists. -/
noncomputable def distance (C : PauliList D) : ℕ∞ :=
  ⨅ (v : BinVec D) (_ : C.IsLogical v), ((bsupp v).card : ℕ∞)

/-- Code states: density operators supported in the code space. -/
def IsCodeState (C : PauliList D) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) : Prop :=
  IsDensity ρ ∧ C.proj 0 * ρ * C.proj 0 = ρ

/-- Erasure of the data region `U` is correctable: the reduced state on `U` is the same for
every code state (p. 15). -/
def Correctable (C : PauliList D) (U : Finset D) : Prop :=
  ∀ ρ σ, C.IsCodeState ρ → C.IsCodeState σ → ptrace U ρ = ptrace U σ

/-- A CSS list: every check is X-type (no Z bits) or Z-type (no X bits). -/
def IsCSS (C : PauliList D) : Prop :=
  ∀ j, (∀ q, C.bin j (q, 1) = 0) ∨ (∀ q, C.bin j (q, 0) = 0)

/-- Every check has weight at most `w`. -/
def WeightLE (C : PauliList D) (w : ℕ) : Prop := ∀ j, (bsupp (C.bin j)).card ≤ w

/-- Every data qubit lies in the support of at most `δ` checks. -/
def IncidenceLE (C : PauliList D) (δ : ℕ) : Prop :=
  ∀ q, (Finset.univ.filter fun j => q ∈ bsupp (C.bin j)).card ≤ δ

/-- The contracted Tanner graph: two data qubits are adjacent when some listed check acts on
both (p. 23). -/
def tannerGraph (C : PauliList D) : SimpleGraph D :=
  SimpleGraph.fromRel fun p q => ∃ j, p ∈ bsupp (C.bin j) ∧ q ∈ bsupp (C.bin j)

end PauliList

/-- The two-qubit stabilizer code generated by `XX` and `ZZ` (both with sign `+`). -/
def bellPairCode : PauliList (Fin 2) where
  r := 2
  bin := ![fun x => if x.2 = 0 then 1 else 0, fun x => if x.2 = 1 then 1 else 0]
  sign := fun _ => 0

/-- Number of edges of a graph leaving a vertex set `A`, `|∂A|` (each counted once, from its
endpoint in `A`). -/
def edgeBdryCard {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (A : Finset W) :
    ℕ := by
  classical
  exact (Finset.univ.filter fun e : W × W => e.1 ∈ A ∧ e.2 ∉ A ∧ H.Adj e.1 e.2).card

/-- The symplectic form restricted to the qubits of `U`, `ω(v, w) = ⟨v_U, w_U⟩`. -/
def sympOn {D : Type*} [Fintype D] (U : Set D) (v w : BinVec D) : ZMod 2 := by
  classical
  exact ∑ q, if q ∈ U then (v (q, 0) * w (q, 1) + v (q, 1) * w (q, 0)) else 0

/-- The rank of the restricted form `ω(v, w) = ⟨v_U, w_U⟩` on `S`: the rank over `𝔽₂` of
its Gram matrix in a basis of `S` (independent of the basis). -/
def cutFormRank {D : Type*} [Fintype D] (S : Submodule (ZMod 2) (BinVec D)) (U : Set D) : ℕ :=
  let b := Module.finBasis (ZMod 2) S
  Matrix.rank (fun i j => sympOn U (b i : BinVec D) (b j : BinVec D))

/-- The operator `A ⊗ B` on the data, where `A` acts on the qubits of `U` and `B` on the
qubits of `Uᶜ`. -/
def cutTensor {D : Type*} [Fintype D] [DecidableEq D] (U : Finset D)
    (A : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
    (B : Matrix ({q : D // q ∉ U} → Fin 2) ({q : D // q ∉ U} → Fin 2) ℂ) :
    Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => A (fun q => x q) (fun q => y q) * B (fun q => x q) (fun q => y q)

end IntrinsicCutCost

end


