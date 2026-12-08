-- Prove2me | Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
-- name    : QuditUnruh_Channel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:29.988701+00:00
-- url     : https://prove2.me/theorems/e0000a15-ae94-5e25-b74f-1414b8c2110a
-- title:
--   Channels from an isometric extension, complementary channels $\mathcal N^C$, tensor powers and Hadamard channels
-- statement:
--   A channel with finite-dimensional input $A'$ is given by the matrix of an isometric extension $V:A'\to B\otimes E$, $V(b,e;a)=\langle b,e|V|a\rangle$, where $B$ and $E$ may be countably infinite.
--
--   1. $(\mathrm{id}_R\otimes\mathcal N)(\rho)=\mathrm{Tr}_E[(I\otimes V)\rho(I\otimes V)^\dagger]$ and $(\mathrm{id}_R\otimes\mathcal N^C)(\rho)=\mathrm{Tr}_B[(I\otimes V)\rho(I\otimes V)^\dagger]$ for a finite reference $R$ (Eqs. (1), (6)); without reference, $\mathcal N(\rho)=\mathrm{Tr}_E(V\rho V^\dagger)$ and $\mathcal N^C(\rho)=\mathrm{Tr}_B(V\rho V^\dagger)$.
--   2. The tensor power $\mathcal N^{\otimes n}$ has the isometric extension $V^{\otimes n}$, $\langle b,e|V^{\otimes n}|a\rangle=\prod_i\langle b_i,e_i|V|a_i\rangle$ (Eqs. (10), (12), (15), (19)).
--   3. (Definition 3) $\mathcal N$ is a **Hadamard channel** if its complementary channel is entanglement breaking: for every finite reference $\mathbb C^r$ and every density matrix $\rho_{RA'}$, $(\mathrm{id}_R\otimes\mathcal N^C)(\rho_{RA'})$ is separable.
--
--   **Formalization Note.** The partial trace over a countable system is a convergent series. Entanglement breaking is stated for every input state with every finite reference; this is equivalent to the paper's formulation (25) with the maximally entangled input.
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Eqs. (1), (6) (pp. 3-4), Definition 2 (p. 4), Eqs. (10)-(19) (pp. 4-6), Definition 3 (p. 6)

import Mathlib
import Definitions.hex_44.hex_01.Def_QuditUnruh_Entropy

/-!
# Channels given by an isometric extension, their complements, tensor powers, Hadamard channels

Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Eq. (1) and (6) (pp. 3-4: the channel
`N(ρ) = Tr_E(U ρ U†)` and its complement `N^C(ρ) = Tr_B(U ρ U†)`), Definition 2 (p. 4, the
cloner as the trace of an isometry), Eqs. (10), (12), (15), (19) (tensor powers `N^{⊗k}`), and
Definition 3 (p. 6): "A noisy quantum channel `N^{A'→B}` is a Hadamard channel if its
complementary channel `(N^C)^{A'→E}` is entanglement breaking."

A channel from a finite-dimensional input `A` (basis `A`) is given by the matrix of an isometric
extension `V : A → ℓ²(B × E)`, written as its coefficient function `V (b, e) a = ⟨b, e|V|a⟩`;
output `B` and environment `E` may be countably infinite. With a finite reference system `R`:

* `(id_R ⊗ N)(ρ) = Tr_E[(I ⊗ V) ρ (I ⊗ V)†]`,
* `(id_R ⊗ N^C)(ρ) = Tr_B[(I ⊗ V) ρ (I ⊗ V)†]`.
-/

namespace QuditUnruh

variable {A B E : Type} [Fintype A]

/-- `(id_R ⊗ N)(ρ)` for the channel `N(ρ) = Tr_E(V ρ V†)` of the isometric extension with
coefficients `V (b, e) a = ⟨b, e|V|a⟩`, applied to an operator `ρ` on `R ⊗ A`:
`⟨r, b|(id ⊗ N)(ρ)|r', b'⟩ = ∑_e ∑_{a, a'} V(b,e;a) ρ_{(r,a),(r',a')} conj V(b',e;a')`. -/
noncomputable def chanBRef {R : Type} (V : B × E → A → ℂ) (ρ : Matrix (R × A) (R × A) ℂ) :
    Matrix (R × B) (R × B) ℂ :=
  fun i j => ∑' e : E, ∑ a : A, ∑ a' : A, V (i.2, e) a * ρ (i.1, a) (j.1, a') * star (V (j.2, e) a')

/-- `(id_R ⊗ N^C)(ρ)` for the complementary channel `N^C(ρ) = Tr_B(V ρ V†)` (Eq. (6)):
`⟨r, e|(id ⊗ N^C)(ρ)|r', e'⟩ = ∑_b ∑_{a, a'} V(b,e;a) ρ_{(r,a),(r',a')} conj V(b,e';a')`. -/
noncomputable def chanERef {R : Type} (V : B × E → A → ℂ) (ρ : Matrix (R × A) (R × A) ℂ) :
    Matrix (R × E) (R × E) ℂ :=
  fun i j => ∑' b : B, ∑ a : A, ∑ a' : A, V (b, i.2) a * ρ (i.1, a) (j.1, a') * star (V (b, j.2) a')

/-- The channel `N(ρ) = Tr_E(V ρ V†)` (Eq. (1)) on an input operator `ρ` on `A`. -/
noncomputable def chanB (V : B × E → A → ℂ) (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  fun b b' => ∑' e : E, ∑ a : A, ∑ a' : A, V (b, e) a * ρ a a' * star (V (b', e) a')

/-- The complementary channel `N^C(ρ) = Tr_B(V ρ V†)` (Eq. (6)) on an input operator `ρ` on
`A`. -/
noncomputable def chanE (V : B × E → A → ℂ) (ρ : Matrix A A ℂ) : Matrix E E ℂ :=
  fun e e' => ∑' b : B, ∑ a : A, ∑ a' : A, V (b, e) a * ρ a a' * star (V (b, e') a')

/-- The isometric extension `V^{⊗n}` of the tensor power `N^{⊗n}` (Eqs. (10), (12), (15),
(19)): input basis `A^n`, output `B^n`, environment `E^n`, with
`⟨b, e|V^{⊗n}|a⟩ = ∏_i ⟨b_i, e_i|V|a_i⟩`. -/
def tensorPow (V : B × E → A → ℂ) (n : ℕ) : (Fin n → B) × (Fin n → E) → (Fin n → A) → ℂ :=
  fun be a => ∏ i, V (be.1 i, be.2 i) (a i)

/-- **Hadamard channel** (Definition 3, p. 6): the complementary channel `N^C` is entanglement
breaking, i.e. for every finite-dimensional reference `R = ℂ^r` and every density matrix
`ρ_{RA}`, the state `(id_R ⊗ N^C)(ρ_{RA})` is separable (a countable convex combination of
product states, Eq. (25)). -/
def IsHadamard (V : B × E → A → ℂ) : Prop :=
  ∀ (r : ℕ) (ρ : Matrix (Fin r × A) (Fin r × A) ℂ), IsDensityMatrix ρ →
    IsSeparable (chanERef V ρ)

end QuditUnruh


