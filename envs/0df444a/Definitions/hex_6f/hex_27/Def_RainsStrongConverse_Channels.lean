-- Prove2me | Definitions.hex_6f.hex_27.Def_RainsStrongConverse_Channels
-- name    : RainsStrongConverse_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:08.450499+00:00
-- url     : https://prove2.me/theorems/6f279f5f-c62a-5fcc-8c4c-5197701acbf3
-- title:
--   Linear maps, CPTP channels, $\mathrm{id}_R\otimes\mathcal N$, tensor powers $\mathcal N^{\otimes n}$, LO, LOCC, PPT-preserving and covariant channels
-- statement:
--   A linear map $\mathcal N_{A\to B}$ from $B(A)$ to $B(B)$ is a $\mathbb C$-linear map between matrix spaces. Maps are specified by their values on the matrix units $|i\rangle\langle j|$.
--
--   * $\mathcal L\otimes\mathcal M$ acts on $AC\to BD$ by $(\mathcal L\otimes\mathcal M)(|i\rangle\langle j|\otimes|k\rangle\langle l|)=\mathcal L(|i\rangle\langle j|)\otimes\mathcal M(|k\rangle\langle l|)$; $\mathrm{id}_R\otimes\mathcal N$ puts the reference system first; $\mathcal N^{\otimes n}$ acts on $A^n\to B^n$ (index type $\mathrm{Fin}\,n\to a$) by $\mathcal N^{\otimes n}(|x\rangle\langle y|)=\bigotimes_i\mathcal N(|x_i\rangle\langle y_i|)$; $\mathrm{id}_{\tilde A}\otimes\mathcal N\otimes\mathrm{id}_{\tilde B}$ maps $\tilde AA\tilde B$ to $\tilde A(B\tilde B)$. The partial trace $\operatorname{tr}_R$ and the partial transpose $T_B$ are linear maps.
--   * $\mathcal N$ is **completely positive** if $\mathrm{id}_R\otimes\mathcal N$ maps positive semidefinite operators to positive semidefinite operators for every finite $R$, **trace preserving** if $\operatorname{tr}\mathcal N(X)=\operatorname{tr}X$, and a **quantum channel** if it is CPTP.
--   * **LO** from $A{:}B$ to $A'{:}B'$: $\mathcal L_{A\to A'}\otimes\mathcal M_{B\to B'}$ with $\mathcal L,\mathcal M$ CPTP.
--   * **LOCC** from $A{:}B$ to $A'{:}B'$ ([37], [38]): the smallest class of maps that contains every one-way round — one party applies a finite instrument $\{\mathcal L_x\}$ (completely positive maps with trace-preserving sum), communicates $x$, and the other applies a channel $\mathcal M_x$, giving $\sum_x\mathcal L_x\otimes\mathcal M_x$ — for either party, and is closed under composition (finitely many rounds; classical memory is kept in the local output systems, which are arbitrary finite systems).
--   * **PPT preserving** from $A{:}B$ to $A'{:}B'$: CPTP $\mathcal P$ with $T_{B'}\circ\mathcal P\circ T_B$ CPTP [21].
--   * **Covariant** channel (25): for unitary representations $U_A$, $V_B$ of a finite group $G$, $\mathcal N(U_A(g)\rho U_A(g)^\dagger)=V_B(g)\mathcal N(\rho)V_B(g)^\dagger$ for every state $\rho$ and $g\in G$; the group average is $\bar\rho_A=\frac1{|G|}\sum_gU_A(g)\rho_AU_A(g)^\dagger$ (26).
--
--   **Formalization Note** The paper does not define LOCC beyond citing [37], [38]; the finite-round definition above is the standard one there. Complete positivity is tested on references $\mathbb C^k$, $k\in\mathbb N$, which covers every finite reference system. No published definition is reused: `QuantumInfo_Channels_CPTP` is the same class of maps but drags the whole `QuantumInfo` stack and has no tensor-power or LOCC API; the published `SequentialLOCC` (Bridge50.P37) is part of a large bundle of another paper's definitions.
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Section II-A "Channels", p. 3; Section II-B, p. 4; Section III-B, Eqs. (25)-(26), p. 5

import Mathlib
import Definitions.hex_0d.hex_69.Def_RainsStrongConverse_Operators

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace RainsStrongConverse

/-!
# Linear maps, channels, LO, LOCC, PPT-preserving operations, covariance

Tomamichel, Wilde, Winter, arXiv:1406.2946v4, Section II-A "Channels", p. 3; Section II-B, p. 4;
Section III-B, Eq. (25), p. 5.

A linear map `N_{A→B}` from `B(A)` to `B(B)` is a `ℂ`-linear map `QMap a b` between matrix
spaces. Every map below is built from its values on the matrix units `|i⟩⟨j|` (`ofKernel`):
`ofKernel K X = Σ_{i,j} X_{ij} K(i,j)`, so `ofKernel K (|i⟩⟨j|) = K(i,j)`.

* `tensorMap L M = L ⊗ M` acts on `AC → BD`; `idTensor r N = id_R ⊗ N` (reference first);
  `tensorPow N n = N^{⊗n}` acts on `(Fin n → a) → (Fin n → b)` (n parallel uses).
* A map is **CP** if `id_R ⊗ N` is positive for every finite reference `R = Fin k`, **TP** if it
  preserves the trace, and a **quantum channel** if it is CPTP.
* **LO** from `A:B` to `A′:B′`: `L ⊗ M` with `L, M` CPTP.
* **LOCC** from `A:B` to `A′:B′` (finite-round local operations and classical communication,
  [37], [38]): the smallest class containing every one-way round (one party applies a finite
  instrument `{L_x}`, communicates `x`, the other applies the channel `M_x`: `Σ_x L_x ⊗ M_x`) and
  closed under composition. Classical memory is kept in the local output registers, which are
  arbitrary finite systems.
* **PPT preserving** from `A:B` to `A′:B′`: CPTP `P` with `T_{B′} ∘ P ∘ T_B` CPTP [21].
* **Covariant** channel (25) for unitary representations `U_A`, `V_B` of a finite group.
-/

/-- Linear maps from `B(ℂ^a)` to `B(ℂ^b)`. -/
abbrev QMap (a b : Type) := Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ

variable {a b c d r s : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  [Fintype s] [DecidableEq s]

/-- The linear map with prescribed values `K i j` on the matrix units `|i⟩⟨j|`:
`X ↦ Σ_{i,j} X_{ij} • K i j`. -/
def ofKernel (K : a → a → Matrix b b ℂ) : QMap a b :=
  ∑ i, ∑ j, (Matrix.entryLinearMap ℂ ℂ i j).smulRight (K i j)

/-- The tensor product `L ⊗ M : B(AC) → B(BD)` of two linear maps,
`(L ⊗ M)(|i⟩⟨j| ⊗ |k⟩⟨l|) = L(|i⟩⟨j|) ⊗ M(|k⟩⟨l|)`. -/
def tensorMap (L : QMap a b) (M : QMap c d) : QMap (a × c) (b × d) :=
  ofKernel fun p q => L (Matrix.single p.1 q.1 1) ⊗ₖ M (Matrix.single p.2 q.2 1)

/-- `id_R ⊗ N : B(RA) → B(RB)`, the map acting as the identity on a reference system `r`. -/
def idTensor (r : Type) [Fintype r] [DecidableEq r] (N : QMap a b) : QMap (r × a) (r × b) :=
  tensorMap LinearMap.id N

/-- Relabelling of a system along a bijection of index types (`X ↦ X` with reindexed rows and
columns); used for the associator of tensor factors. -/
def reindexMap (e : a ≃ b) : QMap a b :=
  (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap

/-- `id_Ã ⊗ N ⊗ id_B̃ : B(ÃAB̃) → B(ÃBB̃)`, with the output regrouped as `Ã : BB̃`. -/
def midApply (N : QMap a b) : QMap ((r × a) × s) (r × (b × s)) :=
  reindexMap (Equiv.prodAssoc r b s) ∘ₗ tensorMap (idTensor r N) LinearMap.id

/-- The tensor-power channel `N^{⊗n} : B(A^n) → B(B^n)` on `(Fin n → a) → (Fin n → b)`,
`N^{⊗n}(|x⟩⟨y|) = ⊗_i N(|x_i⟩⟨y_i|)`. -/
def tensorPow (N : QMap a b) (n : ℕ) : QMap (Fin n → a) (Fin n → b) :=
  ofKernel fun x y => Matrix.of fun u v => ∏ i, N (Matrix.single (x i) (y i) 1) (u i) (v i)

/-- The partial trace `tr_R : B(RS) → B(S)` over the first factor. -/
def ptraceLeft (r s : Type) [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s] :
    QMap (r × s) s :=
  ofKernel fun p q => if p.1 = q.1 then Matrix.single p.2 q.2 1 else 0

/-- The partial transpose `T_B` on `AB` as a linear map (standard product basis). -/
def ptransposeMap (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    QMap (a × b) (a × b) :=
  ofKernel fun p q => Matrix.single (p.1, q.2) (q.1, p.2) 1

/-- Complete positivity: `id_R ⊗ N` maps positive semidefinite operators to positive
semidefinite operators for every finite reference system `R = Fin k`. -/
def IsCP (N : QMap a b) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin k × a) (Fin k × a) ℂ), X.PosSemidef →
    (idTensor (Fin k) N X).PosSemidef

/-- Trace preservation. -/
def IsTP (N : QMap a b) : Prop :=
  ∀ X : Matrix a a ℂ, (N X).trace = X.trace

/-- A quantum channel: a completely positive trace-preserving (CPTP) linear map. -/
def IsCPTP (N : QMap a b) : Prop :=
  IsCP N ∧ IsTP N

/-- A finite quantum instrument `{L_x}_{x}`: completely positive maps whose sum is trace
preserving. -/
def IsInstrument {m : ℕ} (L : Fin m → QMap a b) : Prop :=
  (∀ x, IsCP (L x)) ∧ IsTP (∑ x, L x)

/-- Local operations (LO) from `A:B` to `A′:B′`: `P = L_{A→A′} ⊗ M_{B→B′}` with `L, M` CPTP. -/
def IsLO {a' b' : Type} [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (P : QMap (a × b) (a' × b')) : Prop :=
  ∃ (L : QMap a a') (M : QMap b b'), IsCPTP L ∧ IsCPTP M ∧ P = tensorMap L M

/-- Finite-round LOCC from `A:B` to `A′:B′`. `IsLOCC a b a' b' P` holds for every one-way round
in which Alice applies a finite instrument `{L_x}` and Bob, told `x`, applies a channel `M_x`
(`aliceRound`), the same with the roles exchanged (`bobRound`), and every composition of LOCC
maps (`comp`). -/
inductive IsLOCC : (a b a' b' : Type) → QMap (a × b) (a' × b') → Prop
  | aliceRound {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] (m : ℕ)
      (L : Fin m → QMap a a') (M : Fin m → QMap b b') (hL : IsInstrument L)
      (hM : ∀ x, IsCPTP (M x)) :
      IsLOCC a b a' b' (∑ x, tensorMap (L x) (M x))
  | bobRound {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b'] (m : ℕ)
      (L : Fin m → QMap a a') (M : Fin m → QMap b b') (hL : ∀ x, IsCPTP (L x))
      (hM : IsInstrument M) :
      IsLOCC a b a' b' (∑ x, tensorMap (L x) (M x))
  | comp {a b a' b' a'' b'' : Type} {P : QMap (a × b) (a' × b')} {Q : QMap (a' × b') (a'' × b'')} :
      IsLOCC a b a' b' P → IsLOCC a' b' a'' b'' Q → IsLOCC a b a'' b'' (Q ∘ₗ P)

/-- A PPT-preserving operation from `A:B` to `A′:B′`: a CPTP map `P` such that
`T_{B′} ∘ P ∘ T_B` is CPTP [21]. -/
def IsPPTPreserving {a' b' : Type} [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (P : QMap (a × b) (a' × b')) : Prop :=
  IsCPTP P ∧ IsCPTP (ptransposeMap a' b' ∘ₗ P ∘ₗ ptransposeMap a b)

/-- Covariance (25): `N(U_A(g) ρ U_A(g)†) = V_B(g) N(ρ) V_B(g)†` for every input state `ρ` and every
`g` of the finite group `G`, for unitary representations `U : G →* U(A)`, `V : G →* U(B)`. -/
def IsCovariant {G : Type} [Group G] (U : G →* Matrix.unitaryGroup a ℂ)
    (V : G →* Matrix.unitaryGroup b ℂ) (N : QMap a b) : Prop :=
  ∀ (g : G) (ρ : Matrix a a ℂ), IsDensity ρ →
    N ((U g : Matrix a a ℂ) * ρ * star (U g : Matrix a a ℂ)) =
      (V g : Matrix b b ℂ) * N ρ * star (V g : Matrix b b ℂ)

/-- The group average `ρ̄_A = (1/|G|) Σ_g U_A(g) ρ_A U_A(g)†` (26). -/
def groupAverage {G : Type} [Group G] [Fintype G] (U : G →* Matrix.unitaryGroup a ℂ)
    (ρ : Matrix a a ℂ) : Matrix a a ℂ :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g, (U g : Matrix a a ℂ) * ρ * star (U g : Matrix a a ℂ)

end RainsStrongConverse


