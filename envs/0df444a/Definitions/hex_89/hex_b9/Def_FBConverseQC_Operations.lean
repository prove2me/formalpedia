-- Prove2me | Definitions.hex_89.hex_b9.Def_FBConverseQC_Operations
-- name    : FBConverseQC_Operations
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:10.215262+00:00
-- url     : https://prove2.me/theorems/89b94ac0-5e22-5821-8442-36da263c474e
-- title:
--   Linear maps on matrices, CPTP operations, instruments, adjoint maps, partial traces and transposes, dephasing, $\mathcal E^{\otimes n}$, channel mutual information $I(\mathcal E,\rho_A)$
-- statement:
--   A linear map $\mathcal N_{B|A}:L(H_A)\to L(H_B)$ is a $\mathbb C$-linear map between matrix spaces, specified by its values on the matrix units $|i\rangle\langle j|$.
--
--   * $\mathcal L\otimes\mathcal M$ acts by $|i\rangle\langle j|\otimes|k\rangle\langle l|\mapsto\mathcal L(|i\rangle\langle j|)\otimes\mathcal M(|k\rangle\langle l|)$; $\mathrm{id}_R\otimes\mathcal N$ puts the reference first, so $\mathcal E_{B|A}\rho_{\tilde AA}=(\mathrm{id}_{\tilde A}\otimes\mathcal E)(\rho_{\tilde AA})$ on $\tilde AB$.
--   * Partial traces $\mathrm{Tr}_R$, $\mathrm{Tr}_S$ on $RS$; the partial transpose $t_S$ on the second factor in the classical basis (3); the completely dephasing operation $\mathcal C_{Q|Q}:X\mapsto\sum_i|i\rangle\langle i|X|i\rangle\langle i|$ (Section V B).
--   * The **adjoint map** $\mathcal N^\dagger$ is the unique linear map with $\mathrm{Tr}\,Y^\dagger\mathcal N(X)=\mathrm{Tr}\,(\mathcal N^\dagger Y)^\dagger X$ (p. 2).
--   * $\mathcal N$ is **completely positive** if $\mathrm{id}_R\otimes\mathcal N$ is positive for every finite reference $R$, **trace preserving** if $\mathrm{Tr}\,\mathcal N(X)=\mathrm{Tr}\,X$; an **operation** is a CPTP map. An **instrument** $\{\mathcal N(w)\}_{w}$ is a finite family of completely positive maps whose sum is an operation.
--   * $\mathcal E^{\otimes n}:L(A^n)\to L(B^n)$ on index types $\mathrm{Fin}\,n\to a$, $\mathcal E^{\otimes n}(|x\rangle\langle y|)=\bigotimes_i\mathcal E(|x_i\rangle\langle y_i|)$ (162); the tensor power of an operator on $\tilde AB$ reordered to $\tilde A^nB^n$.
--   * The **channel mutual information** (128): $I(\mathcal E,\rho_A)=S(\rho_A)+S(\mathcal E(\rho_A))-S(\mathcal E_{B|A}\rho_{\tilde AA})$, in bits.
--
--   **Formalization Note** Complete positivity is tested on references $\mathbb C^k$, $k\in\mathbb N$, which covers every finite reference system. The platform's `WildeQIT.QChannel` (Kraus form) and `QuantumInfo_Channels_CPTP` describe the same maps but in other APIs; the predicate form is kept so that classes of bipartite maps (L, LC1, PPT) can be stated directly. `WildeQIT.EADamping.channelMutualInfo` is the supremum over inputs, a different object from $I(\mathcal E,\rho)$ at a fixed $\rho$.
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Section II, Eqs. (1)-(3), pp. 1-2; Section V B, p. 10; Eqs. (128), (162), pp. 11-12

import Mathlib
import Definitions.hex_5d.hex_f2.Def_FBConverseQC_Operators

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace FBConverseQC

/-!
# Linear maps, operations, instruments, adjoints, tensor products

Matthews, Wehner, arXiv:1210.4722v2, Section II (pp. 1-2): sub-operations and operations
(CPTP maps), Kraus form (1), adjoint maps, instruments, the identity `id_{Q̃|Q}` (2) and the
transpose `t_{Q|Q}` (3); Section V D (p. 11): `E^{⊗n}`; Section V B (p. 10): the completely
dephasing operation `C_{Q|Q}`.

A linear map `N_{B|A} : L(H_A) → L(H_B)` is a `ℂ`-linear map `QMap a b` between matrix spaces.
Maps are built from their values on the matrix units `|i⟩⟨j|` (`ofKernel`).
-/

/-- Linear maps `L(ℂ^a) → L(ℂ^b)`. -/
abbrev QMap (a b : Type) := Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ

variable {a b c d r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]

/-- The linear map with prescribed values `K i j` on the matrix units `|i⟩⟨j|`:
`X ↦ Σ_{i,j} X_{ij} • K i j`. -/
def ofKernel (K : a → a → Matrix b b ℂ) : QMap a b :=
  ∑ i, ∑ j, (Matrix.entryLinearMap ℂ ℂ i j).smulRight (K i j)

/-- The tensor product `L ⊗ M : L(AC) → L(BD)` of two linear maps,
`(L ⊗ M)(|i⟩⟨j| ⊗ |k⟩⟨l|) = L(|i⟩⟨j|) ⊗ M(|k⟩⟨l|)` (written `L_{B|A} M_{D|C}` in the paper). -/
def tensorMap (L : QMap a b) (M : QMap c d) : QMap (a × c) (b × d) :=
  ofKernel fun p q => L (Matrix.single p.1 q.1 1) ⊗ₖ M (Matrix.single p.2 q.2 1)

/-- `id_R ⊗ N : L(RA) → L(RB)`; for instance `E_{B|A} ρ_{ÃA} = (id_Ã ⊗ E)(ρ_{ÃA})`. -/
def idTensor (r : Type) [Fintype r] [DecidableEq r] (N : QMap a b) : QMap (r × a) (r × b) :=
  tensorMap LinearMap.id N

/-- Relabelling of a system along a bijection of index types (reindexed rows and columns). -/
def reindexMap (e : a ≃ b) : QMap a b :=
  (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap

/-- The partial trace `Tr_R : L(RS) → L(S)` over the first factor. -/
def ptraceLeft (r s : Type) [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s] :
    QMap (r × s) s :=
  ofKernel fun p q => if p.1 = q.1 then Matrix.single p.2 q.2 1 else 0

/-- The partial trace `Tr_S : L(RS) → L(R)` over the second factor. -/
def ptraceRight (r s : Type) [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s] :
    QMap (r × s) r :=
  ofKernel fun p q => if p.2 = q.2 then Matrix.single p.1 q.1 1 else 0

/-- The partial transpose `t_{S|S}` on the second factor of `RS`, in the classical (product) basis
(Eq. (3)): `|i⟩⟨i'| ⊗ |j⟩⟨j'| ↦ |i⟩⟨i'| ⊗ |j'⟩⟨j|`. -/
def ptransposeMap (r s : Type) [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s] :
    QMap (r × s) (r × s) :=
  ofKernel fun p q => Matrix.single (p.1, q.2) (q.1, p.2) 1

/-- The adjoint map `N† : L(H_B) → L(H_A)` of `N : L(H_A) → L(H_B)` (p. 2), the unique linear map
with `Tr Y† (N X) = Tr (N† Y)† X` for all `X, Y`; explicitly
`(N† Y)_{ij} = Σ_{k,l} Y_{kl} · conj (N(|i⟩⟨j|)_{kl})`. -/
def adjointMap (N : QMap a b) : QMap b a :=
  ofKernel fun k l => Matrix.of fun i j => star (N (Matrix.single i j 1) k l)

/-- The completely dephasing operation `C_{Q|Q}` in the classical basis (Section V B, p. 10):
`X ↦ Σ_i |i⟩⟨i| X |i⟩⟨i|`. -/
def dephaseMap (q : Type) [Fintype q] [DecidableEq q] : QMap q q :=
  ofKernel fun i j => if i = j then Matrix.single i i 1 else 0

/-- Complete positivity: `id_R ⊗ N` maps positive semidefinite operators to positive
semidefinite operators for every finite reference system `R = Fin k`. -/
def IsCP (N : QMap a b) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin k × a) (Fin k × a) ℂ), X.PosSemidef →
    (idTensor (Fin k) N X).PosSemidef

/-- Trace preservation. -/
def IsTP (N : QMap a b) : Prop :=
  ∀ X : Matrix a a ℂ, (N X).trace = X.trace

/-- An *operation* `N ∈ ops(A → B)`: a completely positive, trace-preserving linear map (p. 2). -/
def IsCPTP (N : QMap a b) : Prop :=
  IsCP N ∧ IsTP N

/-- A finite instrument `{N(w)}_{w ∈ Fin m}` (p. 2): completely positive maps (sub-operations)
whose sum is an operation. (Each `N(w)` is then trace non-increasing.) -/
def IsInstrument {m : ℕ} (N : Fin m → QMap a b) : Prop :=
  (∀ w, IsCP (N w)) ∧ IsTP (∑ w, N w)

/-- The tensor power `E^{⊗n} : L(A^n) → L(B^n)` on `(Fin n → a) → (Fin n → b)` (Eq. (162)),
`E^{⊗n}(|x⟩⟨y|) = ⊗_i E(|x_i⟩⟨y_i|)`. -/
def tensorPow (N : QMap a b) (n : ℕ) : QMap (Fin n → a) (Fin n → b) :=
  ofKernel fun x y => Matrix.of fun u v => ∏ i, N (Matrix.single (x i) (y i) 1) (u i) (v i)

/-- The `n`-fold tensor power of an operator `φ_{ÃB}` on `ÃB`, reordered from `(ÃB)^n` to
`Ã^n B^n` (index type `(Fin n → a) × (Fin n → b)`):
`(φ^{⊗n})_{(x,y),(x',y')} = Π_i φ_{(x_i,y_i),(x'_i,y'_i)}`. -/
def tensorPowOp (φ : Matrix (a × b) (a × b) ℂ) (n : ℕ) :
    Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
  Matrix.of fun u v => ∏ i, φ (u.1 i, u.2 i) (v.1 i, v.2 i)

/-- The quantum mutual information of the channel `E` at the input `ρ_A` (Eq. (128)), in bits:
`I(E, ρ_A) = S(ρ_A) + S(E(ρ_A)) − S(E_{B|A} ρ_{ÃA})`, the mutual information between `Ã` and `B`
in the state `(id_Ã ⊗ E)(ρ_{ÃA})`. -/
def chanMutualInfo (E : QMap a b) (ρ : Matrix a a ℂ) : ℝ :=
  vnEntropy ρ + vnEntropy (E ρ) - vnEntropy (idTensor a E (purif ρ))

end FBConverseQC


