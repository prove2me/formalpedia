-- Prove2me | Definitions.hex_5f.hex_eb.Def_ManyBodyChirality_LocalCircuit
-- name    : ManyBodyChirality_LocalCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:50.239411+00:00
-- url     : https://prove2.me/theorems/5febe9d5-9dd4-57a1-8e8c-2ff3f0241a85
-- title:
--   Finite-depth local circuits, LO maps, LO-chirality, LU-imaginarity and two-way LO equivalence of state families
-- statement:
--   Let the qudits sit on the vertices of a graph with distance $\mathrm{dist}$.
--
--   1. A **layer of range $s$** is a tensor product of unitary gates acting on pairwise disjoint blocks of sites, each block of diameter at most $s$; a **depth-$r$ range-$s$ circuit** is a product of $r$ layers.
--   2. An **LO map** (Definition 1, eq. (122)) is $\sigma\mapsto\mathrm{Tr}_{\mathrm{anc}}[U(\sigma\otimes|0\rangle\langle0|^{\otimes n})U^\dagger]$ with an ancilla of dimension $D+1$ at every site and $U$ a circuit acting on $\mathbb C^d\otimes\mathbb C^{D+1}$ per site. No symmetry constraint is imposed on $U$.
--   3. A family $\rho_m$ of states on the honeycomb tori is **LO-chiral** (Definition 1) if for all $r,s,D$ there is $m_0$ such that for every $m\ge m_0$ no LO map from a depth-$r$ range-$s$ circuit with ancilla dimension $D+1$ sends $\rho_m$ to $\rho_m^*$.
--   4. It is **LU-imaginary** (Definitions 4, 11) if for all $r,s$ there is $m_0$ such that for $m\ge m_0$ and every depth-$r$ range-$s$ circuit $U$, $\sigma=U\rho_mU^\dagger$ satisfies $\sigma^*\neq\sigma$.
--   5. Two families are **two-way LO equivalent**, $\rho\simeq\sigma$ (p. 7), if for some uniform $(r,s,D)$ there are, on arbitrarily large tori, LO maps $\rho_m\mapsto\sigma_m$ and $\sigma_m\mapsto\rho_m$.
--
--   **Formalization Note** On one finite lattice every unitary is a circuit and $\rho$, $\rho^*$ are unitarily equivalent, so chirality and imaginarity are properties of the family, with depth, range and ancilla dimension fixed before the system grows. Definition 11's "in some tensor product basis" is absorbed into $U$ (a product change of basis is one layer of single-site gates). Distances are honeycomb graph distances; blocks are the fibres of a map from sites to sites.
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 4 (Definition 1), p. 9 (Definition 4), p. 32 (eq. (122)), pp. 55–56 (Definition 11), p. 7 (eq. (10))

import Mathlib
import Definitions.hex_6a.hex_2f.Def_ManyBodyChirality_Honeycomb

open Matrix

namespace ManyBodyChirality

/-!
# Finite-depth local circuits, LO maps, LO-chirality and LU-imaginarity (Definitions 1, 4, 11)

T. D. Ellison et al., *Many-body chirality of topological stabilizer states*, arXiv:2606.20472v1,
Definition 1 (p. 4), Definition 4 (p. 9), eq. (122) (p. 32), Definition 11 (pp. 55–56).

**Definition 1.** `ρ` is LO-chiral if `ρ* ≠ Tr_A[U(ρ ⊗ |0^n⟩⟨0^n|_A)U†]` for every finite-depth
unitary `U` and constant-density ancilla state `|0^n⟩_A`; no symmetry constraint on `U`.
**Definition 4.** `ρ` is LU-imaginary if `σ ≠ σ*` for `σ = UρU†` and every finite-depth `U`.

**Formalization Note.**
* A *layer of range `s`* on a set of sites `V` with metric `dist` and site space `Q` is a tensor
  product of unitary gates acting on pairwise disjoint blocks of sites, each block of diameter
  `≤ s`: the blocks are the fibres of a map `blk : V → V`, and the layer is
  `⊗_b u_b` in the product basis. A *depth-`r` range-`s` circuit* is a product of `r` such layers
  (identity layers allowed, so this is depth at most `r`).
* On one finite lattice every unitary is a circuit, and `ρ`, `ρ*` always have the same spectrum,
  so chirality is a property of the family `m ↦ ρ_{3(m+1)}`: depth `r`, gate range `s` and the
  ancilla dimension are fixed before the system grows. `LOChiral ρ` says: for all `r, s, D` there
  is `m₀` such that for every `m ≥ m₀` no depth-`r` range-`s` LO map with an ancilla of dimension
  `D + 1` per site sends `ρ_m` to `ρ_m*`. Its negation is the existence of uniform `(r, s, D)`
  with such maps on arbitrarily large tori. `LUImaginary` is the same with unitaries and the
  conclusion `(UρU†)* ≠ UρU†`.
* LO map: `σ ↦ Tr_anc[U(σ ⊗ |0⟩⟨0|^{⊗n})U†]`, the ancilla qudit at every site of dimension
  `D + 1` starting in `|0⟩`, the circuit acting on site spaces `ℂ^d ⊗ ℂ^{D+1}`.
* Definition 11's "in some tensor product basis" is absorbed into `U`: a product change of basis is
  one extra layer of single-site gates.
-/

section circuits

variable {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]

/-- A single layer of range `s`: unitary gates on disjoint blocks (fibres of `blk`) of diameter
at most `s`, `U = ⊗_b u_b`. -/
def IsLayer (dist : V → V → ℕ) (s : ℕ) (U : Matrix (V → Q) (V → Q) ℂ) : Prop :=
  ∃ blk : V → V, (∀ v w, blk v = blk w → dist v w ≤ s) ∧
    ∃ u : ∀ b : V, Matrix ({v // blk v = b} → Q) ({v // blk v = b} → Q) ℂ,
      (∀ b, u b ∈ Matrix.unitaryGroup ({v // blk v = b} → Q) ℂ) ∧
      U = Matrix.of fun x y => ∏ b, u b (fun v => x v.1) (fun v => y v.1)

/-- A depth-`r`, range-`s` local unitary circuit: a product of `r` layers of range `s`. -/
def IsCircuit (dist : V → V → ℕ) (r s : ℕ) (U : Matrix (V → Q) (V → Q) ℂ) : Prop :=
  ∃ layer : Fin r → Matrix (V → Q) (V → Q) ℂ,
    (∀ i, IsLayer dist s (layer i)) ∧ U = (List.ofFn layer).prod

end circuits

section LO

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `σ ⊗ |0⟩⟨0|^{⊗V}` with an ancilla of dimension `D + 1` at every site; the site space is
`ℂ^d ⊗ ℂ^{D+1}`. -/
def appendAnc (d D : ℕ) (σ : Matrix (V → ZMod d) (V → ZMod d) ℂ) :
    Matrix (V → ZMod d × Fin (D + 1)) (V → ZMod d × Fin (D + 1)) ℂ :=
  Matrix.of fun x y =>
    if (∀ v, (x v).2 = 0) ∧ (∀ v, (y v).2 = 0) then σ (fun v => (x v).1) (fun v => (y v).1) else 0

/-- Partial trace over the ancillas. -/
def traceAnc (d D : ℕ) (τ : Matrix (V → ZMod d × Fin (D + 1)) (V → ZMod d × Fin (D + 1)) ℂ) :
    Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  Matrix.of fun x y => ∑ a : V → Fin (D + 1), τ (fun v => (x v, a v)) (fun v => (y v, a v))

/-- The LO map `σ ↦ Tr_anc[U(σ ⊗ |0⟩⟨0|)U†]` (Definition 1, eq. (3); eq. (122)). -/
def LOmap (d D : ℕ) [NeZero d] (U : Matrix (V → ZMod d × Fin (D + 1)) (V → ZMod d × Fin (D + 1)) ℂ)
    (σ : Matrix (V → ZMod d) (V → ZMod d) ℂ) : Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  traceAnc d D (U * appendAnc d D σ * Uᴴ)

end LO

/-- **Definition 1 (LO-chirality), for a family of states on the honeycomb tori.** For every depth
`r`, gate range `s` (honeycomb graph distance) and ancilla dimension `D + 1` there is `m₀` such that
on every torus `Λ_{3(m+1)}` with `m ≥ m₀` no LO map built from a depth-`r` range-`s` circuit sends
`ρ_m` to `ρ_m*`. -/
def LOChiral (d : ℕ) [NeZero d] (ρ : ∀ m : ℕ, Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) :
    Prop :=
  ∀ r s D : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
    ∀ U : Matrix (Vert m → ZMod d × Fin (D + 1)) (Vert m → ZMod d × Fin (D + 1)) ℂ,
      IsCircuit hdist r s U → LOmap d D U (ρ m) ≠ conjM (ρ m)

/-- **Definition 4 (LU-imaginarity), for a family of states on the honeycomb tori.** For every
depth `r` and gate range `s` there is `m₀` such that for every `m ≥ m₀` and every depth-`r`
range-`s` circuit `U`, `σ = U ρ_m U†` is not real: `σ* ≠ σ`. -/
def LUImaginary (d : ℕ) [NeZero d] (ρ : ∀ m : ℕ, Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) :
    Prop :=
  ∀ r s : ℕ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
    ∀ U : Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ,
      IsCircuit hdist r s U → conjM (U * ρ m * Uᴴ) ≠ U * ρ m * Uᴴ

/-- Two-way LO equivalence of two families, `ρ ≃ σ` (p. 7): uniform `(r, s, D)` such that on
arbitrarily large tori there are LO maps `ρ_m ↦ σ_m` and `σ_m ↦ ρ_m` of depth `r`, range `s` and
ancilla dimension `D + 1`. -/
def LOEquiv (d : ℕ) [NeZero d] (ρ σ : ∀ m : ℕ, Matrix (Vert m → ZMod d) (Vert m → ZMod d) ℂ) :
    Prop :=
  ∃ r s D : ℕ, ∀ m₀ : ℕ, ∃ m, m₀ ≤ m ∧
    ∃ U₁ U₂ : Matrix (Vert m → ZMod d × Fin (D + 1)) (Vert m → ZMod d × Fin (D + 1)) ℂ,
      IsCircuit hdist r s U₁ ∧ IsCircuit hdist r s U₂ ∧
      LOmap d D U₁ (ρ m) = σ m ∧ LOmap d D U₂ (σ m) = ρ m

end ManyBodyChirality


