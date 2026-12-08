-- Prove2me | Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
-- name    : DepthOneCSS_Coupling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:08:00.850712+00:00
-- url     : https://prove2.me/theorems/bf64837f-c987-5d65-abec-78f00e2818a9
-- title:
--   The coupling $W=U_MV_N$, $E$, $E^{-T}$, the coupled code, the sets $F_i$ and the parity layer $D_\oplus$
-- statement:
--   Seed qubits $\sigma$, kernel qubits $\kappa$, $M\in\mathbb F_2^{\sigma\times\kappa}$, $N\in\mathbb F_2^{\kappa\times\sigma}$. $U_M$ (kernel $q$ controls a CNOT onto seed $i$ when $M_{iq}=1$) acts on basis states as $(s,u)\mapsto(s+Mu,u)$; the twist $V_N$ (seed $i$ onto kernel $q$ when $N_{qi}=1$) as $(s,u)\mapsto(s,u+Ns)$; $W=U_MV_N$ ($V_N$ first). $E=\begin{pmatrix}I+MN&M\\N&I\end{pmatrix}$ and $E^{-T}=\begin{pmatrix}I&N^T\\M^T&I+M^TN^T\end{pmatrix}$. The **coupled code** has $Q_X=E(S_X\oplus K_X)$, $Q_Z=E^{-T}(S_Z\oplus K_Z)$ (Appendix A 1), and $W(S\otimes K)$ is the image of the product code space. $F_i=\{i\}\cup\{q:M_{iq}=1\}$; the sets are disjoint when each kernel qubit controls at most one CNOT. $p(x)_i=x_i+\sum_qM_{iq}x_q$ is the parity of $x$ on $F_i$ (for an X support, its seed support). The **parity layer** of $D=\mathrm{diag}(e^{i\varphi(s)})$ is $D_\oplus=\mathrm{diag}(e^{i\varphi(p(x))})$ (Eq. (17)). Also: $\sum_{i\in z}\mathbf 1_{F_i}$, the partition into the sets $F_i$ and singletons, the qubits of $F_i$ in no other set, the embedding $u\mapsto(0,u)$, the projection $\pi(s,u)=s$, relabelling of operators, and the reversed (X-basis) coupling $(s,u)\mapsto E^{-T}(s,u)$.
--
--   **Formalization Note** Encoding notes: qubits are finite types; a set of qubits is its indicator vector in 𝔽₂^qubits; distances are ℕ∞-valued with ∞ for an empty minimum.
-- source:
--   Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Sec. IV A p. 6 (Eq. (9)); Eq. (13) p. 6; Eq. (A1) p. 15; Eq. (17) p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators

set_option autoImplicit false

/-!
Seed, kernel and coupling (Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Sec. IV A, p. 6;
Eq. (13), p. 6; Appendix A 1, Eq. (A1), p. 15; parity layer, Eq. (17), p. 7).

The seed lives on the qubits `σ` (`m` qubits), the kernel on the qubits `κ` (`r` qubits), and the
coupled code on `σ ⊕ κ`. `M ∈ 𝔽₂^{σ×κ}` and `N ∈ 𝔽₂^{κ×σ}`.
* `U_M`: kernel qubit `q` controls a CNOT onto seed qubit `i` when `M_iq = 1`. All these CNOTs
  commute (no control is a target), and together they map `|s, u⟩ ↦ |s + M u, u⟩`.
* `V_N` (the twist, applied first): a CNOT from seed qubit `i` onto kernel qubit `q` when
  `N_qi = 1`; together `|s, u⟩ ↦ |s, u + N s⟩`.
* `W = U_M V_N`, `Q = W (S ⊗ K)` (Eq. (9)).
-/

namespace DepthOneCSS

open Finset Matrix

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

/-- Seed part of a string on `σ ⊕ κ`. -/
def seedPart (x : BVec (σ ⊕ κ)) : BVec σ := fun i => x (Sum.inl i)

/-- Kernel part of a string on `σ ⊕ κ`. -/
def kernelPart (x : BVec (σ ⊕ κ)) : BVec κ := fun q => x (Sum.inr q)

/-- Action of `U_M` on computational basis strings: `(s, u) ↦ (s + M u, u)`. -/
def uMap (M : Matrix σ κ (ZMod 2)) (x : BVec (σ ⊕ κ)) : BVec (σ ⊕ κ) :=
  joinVec (seedPart x + M *ᵥ kernelPart x) (kernelPart x)

/-- Action of the twist `V_N` on computational basis strings: `(s, u) ↦ (s, u + N s)`. -/
def vMap (N : Matrix κ σ (ZMod 2)) (x : BVec (σ ⊕ κ)) : BVec (σ ⊕ κ) :=
  joinVec (seedPart x) (kernelPart x + N *ᵥ seedPart x)

/-- The CNOT circuit `U_M` (kernel controls, seed targets). -/
def opU (M : Matrix σ κ (ZMod 2)) : Op (σ ⊕ κ) := permOp (uMap M)

/-- The twist `V_N` (seed controls, kernel targets). -/
def opV (N : Matrix κ σ (ZMod 2)) : Op (σ ⊕ κ) := permOp (vMap N)

/-- The coupling `W = U_M V_N` (`V_N` acts first), Eq. (9). -/
def opW (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) : Op (σ ⊕ κ) := opU M * opV N

/-- `E = [[I + M N, M], [N, I]]` of Eq. (13). -/
def matE (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    Matrix (σ ⊕ κ) (σ ⊕ κ) (ZMod 2) :=
  Matrix.fromBlocks (1 + M * N) M N 1

/-- `E^{-T} = [[I, Nᵀ], [Mᵀ, I + Mᵀ Nᵀ]]` of Eq. (A1). -/
def matEinvT (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    Matrix (σ ⊕ κ) (σ ⊕ κ) (ZMod 2) :=
  Matrix.fromBlocks 1 Nᵀ Mᵀ (1 + Mᵀ * Nᵀ)

/-- The coupled code `Q` in binary form (Appendix A 1, p. 15): `Q_X = E(S_X ⊕ K_X)` and
`Q_Z = E^{-T}(S_Z ⊕ K_Z)`. That this is the code `W(S ⊗ K)` is Eqs. (11)-(13). -/
def coupledCode (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) : CSSCode (σ ⊕ κ) :=
  ⟨(prodSub S.SX K.SX).map (matE M N).mulVecLin,
    (prodSub S.SZ K.SZ).map (matEinvT M N).mulVecLin⟩

/-- `F_i = {i} ∪ {q : M_iq = 1}`: seed qubit `i` and the kernel qubits controlling CNOTs onto
it (p. 6). -/
def setF (M : Matrix σ κ (ZMod 2)) (i : σ) : Finset (σ ⊕ κ) :=
  insert (Sum.inl i) ((univ.filter fun q => M i q = 1).map Function.Embedding.inr)

/-- The sets `F_i` are disjoint: every kernel qubit controls at most one CNOT. -/
def SetsDisjoint (M : Matrix σ κ (ZMod 2)) : Prop :=
  ∀ q i j, M i q = 1 → M j q = 1 → i = j

/-- The parities of the sets `F_i` on a string `x`: `p(x)_i = x_i + ∑_q M_iq x_q`. For an X
support `v` this is its seed support (p. 7). -/
def parities (M : Matrix σ κ (ZMod 2)) (x : BVec (σ ⊕ κ)) : BVec σ :=
  seedPart x + M *ᵥ kernelPart x

/-- `∑_{i ∈ z} 1_{F_i}`: the support of `∏_{i ∈ z} Z(F_i)` (a kernel qubit in an even number of
the sets drops out). -/
def zImage (M : Matrix σ κ (ZMod 2)) (z : BVec σ) : BVec (σ ⊕ κ) := joinVec z (Mᵀ *ᵥ z)

/-- A seed vector placed on the seed qubits. -/
def inlVec (a : BVec σ) : BVec (σ ⊕ κ) := joinVec a 0

/-- A kernel vector placed on the kernel qubits. -/
def inrVec (u : BVec κ) : BVec (σ ⊕ κ) := joinVec 0 u

/-- The parity layer `D⊕ = f(Z(F_1), …, Z(F_m))` of the diagonal seed gate
`D = diag(e^{iφ(s)})` (Eq. (17)): phase `e^{iφ(p(x))}` on `|x⟩`. -/
noncomputable def parityLayer (M : Matrix σ κ (ZMod 2)) (φ : BVec σ → ℝ) : Op (σ ⊕ κ) :=
  diagPhase fun x => φ (parities M x)

/-- The coupled code space `W (S ⊗ K)`. -/
noncomputable def coupledSpace (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) : Submodule ℂ (Vec (σ ⊕ κ)) :=
  (codeSpace (S.prod K)).map (opW M N).mulVecLin

/-- The number of sets `F_i` containing kernel qubit `q`. -/
def setsContaining (M : Matrix σ κ (ZMod 2)) (q : κ) : ℕ :=
  (univ.filter fun i => M i q = 1).card

/-- `|F_i|`. -/
def setFCard (M : Matrix σ κ (ZMod 2)) (i : σ) : ℕ := (setF M i).card

/-- The partition of `σ ⊕ κ` into the sets `F_i` (for disjoint sets), with singletons for the
kernel qubits outside every set: seed qubit `i` and the kernel qubits of `F_i` get label
`inl i`, any other kernel qubit `q` gets label `inr q`. -/
noncomputable def partitionF (M : Matrix σ κ (ZMod 2)) : σ ⊕ κ → σ ⊕ κ
  | Sum.inl i => Sum.inl i
  | Sum.inr q => open Classical in
      if h : ∃ i, M i q = 1 then Sum.inl h.choose else Sum.inr q

/-- The qubits of `F_i` that lie in no other set `F_j` (the possible copies of seed qubit `i`,
Lemma 1, p. 17). -/
def privateQubits (M : Matrix σ κ (ZMod 2)) (i : σ) : Finset (σ ⊕ κ) :=
  (setF M i).filter fun x => ∀ j, j ≠ i → x ∉ setF M j

/-- The embedding `u ↦ (0, u)` of kernel vectors, as a linear map. -/
def inrLin : BVec κ →ₗ[ZMod 2] BVec (σ ⊕ κ) :=
  (LinearEquiv.sumArrowLequivProdArrow σ κ (ZMod 2) (ZMod 2)).symm.toLinearMap ∘ₗ
    LinearMap.inr (ZMod 2) (BVec σ) (BVec κ)

/-- The projection `π(s, u) = s` onto the seed qubits, as a linear map. -/
def projSeed : BVec (σ ⊕ κ) →ₗ[ZMod 2] BVec σ := LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inl

/-- An operator on `ι` transported to `ι'` along a relabelling `e : ι ≃ ι'`. -/
def reindexOp {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') (D : Op ι) : Op ι' :=
  Matrix.of fun x y => D (fun j => x (e j)) (fun j => y (e j))

/-- The X-basis version of the coupling (all CNOTs reversed, `H^{⊗n} W H^{⊗n}`): the basis
permutation `(s, u) ↦ E^{-T}(s, u)`, i.e. first a CNOT from kernel qubit `q` onto seed qubit `i`
for `N_qi = 1`, then a CNOT from seed qubit `i` onto kernel qubit `q` for `M_iq = 1`. -/
def opWrev (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) : Op (σ ⊕ κ) :=
  permOp fun x => matEinvT M N *ᵥ x

end DepthOneCSS


