-- Prove2me | Definitions.hex_fd.hex_de.Def_GongMSD_Codes
-- name    : GongMSD_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:15:02.888082+00:00
-- url     : https://prove2.me/theorems/fdde46b7-050d-53ef-ab76-b2dfbcd4ef86
-- title:
--   X-generator matrices, Z/X-distances, the orthogonality conditions (41), (42), (63), (67), (109), CSS code states and qudit Paulis
-- statement:
--   A matrix $G$ over a field has rows $g_a$, $a=0,\dots,m-1$ (the paper's row $a+1$), the first $k$ logical. $\mathcal G$ = span of all rows, $\mathcal G_0$ = span of rows $a\ge k$. Definition 3.1: $G$ is an X-generator matrix if $1\le k\le m$ and the rows are linearly independent. Distances in $\mathbb N\cup\{\infty\}$ ($\min\emptyset=\infty$): $d_Z=\min\{\mathrm{wt}\,v:v\perp\mathcal G_0,v\not\perp\mathcal G\}$, $d_X=\min\{\mathrm{wt}\,v:v\in\mathcal G\setminus\mathcal G_0\}$, $d(C)$ the minimum weight of a nonzero codeword. Orthogonality conditions over all index triples (repetitions allowed): (67) $\sum_ig_{ai}g_{bi}g_{ci}=[a=b=c<k]$; (42) $\sum_i\Gamma_ig_{ai}^4g_{bi}^2g_{ci}=\tau_a[a=b=c<k]$, (41) the case $\Gamma=\tau=1$; (63) $\sum_i\prod_jg_{a_j,i}^{2^{j-1}}=[a_1=\dots=a_s<k]$; $\Lambda_\Gamma(x,y,z)=\sum_i\Gamma_ix_i^{e_0}y_i^{e_1}z_i^{e_2}$ and $\Lambda_\Gamma$-orthogonal spaces (109). Quantum: code states $|\bar u\rangle=\sum_{g\in\mathcal G_0}|\sum_{a<k}u_ag_a+g\rangle$ (unnormalized), the code space, $X(v)$, $Z(v)|x\rangle=(-1)^{\mathrm{tr}(v\cdot x)}|x\rangle$, the quantum Z-distance, transversal diagonal gates, the encoding isometry $E|u\rangle=|\sum_au_ag_a\rangle$, $U_7^\beta[g]$ and $Z^e[g]$ (Eq. (165)).
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Definition 3.1 and Proposition 3.2, p. 14; Eqs. (40)-(43), (63), (67), (107)-(109), (165)-(167)

import Mathlib
import Definitions.hex_48.hex_b7.Def_GongMSD_GaloisQudit

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-!
# X-generator matrices, CSS code states, distances and the orthogonality conditions

arXiv:2608.09727v1, Definition 3.1 and Proposition 3.2 (p. 14), Eqs. (40)-(42), (63), (67),
(107)-(109), (167).

A matrix `G` over a field `F` has rows `G a` (`a : Fin m`, 0-based: the paper's row `a+1`) and
columns labelled by a finite type `ι` (the physical qudits). The first `k` rows are logical, the
others are X stabilizers ("`1 ≤ a ≤ k`" is `a.val < k`).

* `rowSpace G = 𝒢`, `stabSpace G k = 𝒢₀`; `IsXGenerator G k`: `1 ≤ k ≤ m` and the rows are
  linearly independent (Definition 3.1, full rank).
* `zDistance G k = min{wt v : v ⊥ 𝒢₀, v ̸⊥ 𝒢}` (the combinatorial form of Proposition 3.2; every
  construction's distance `d`), `xDistance G k = min{wt v : v ∈ 𝒢 \ 𝒢₀}`; both in `ℕ∞` with
  `min ∅ = ⊤`. `minDistance C` is the minimum weight of a nonzero codeword (`⊤` for `C = 0`).
* Orthogonality conditions over all index triples (repetitions allowed): three-orthogonality
  (Eqs. (40), (67)), twisted three-orthogonality w.r.t. `(Γ, τ)` (Eq. (42); Eq. (41) is
  `Γ = τ = 1`), twisted `s`-orthogonality (Eq. (63)), and `Λ_Γ`-orthogonality of a space for
  `λ(x,y,z) = x^{e₀} y^{e₁} z^{e₂}` (Eqs. (107)-(109)).
* Galois-qudit states on `ι → F` (`F = F_{2^s}`): code states
  `|ū⟩ = Σ_{g ∈ 𝒢₀} |Σ_{a<k} u_a g_a + g⟩` (Eq. (167), unnormalised), the code space, the
  qudit Paulis `X(v)|x⟩ = |x + v⟩`, `Z(v)|x⟩ = (-1)^{tr(v·x)}|x⟩`, and transversal diagonal gates.
-/

section Classical

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- `𝒢`: the span of all rows. -/
def rowSpace (G : Fin m → ι → F) : Submodule F (ι → F) := Submodule.span F (Set.range G)

/-- `𝒢₀`: the span of the rows `a` with `k ≤ a` (the X stabilizers). -/
def stabSpace (G : Fin m → ι → F) (k : ℕ) : Submodule F (ι → F) :=
  Submodule.span F {v | ∃ a : Fin m, k ≤ a.val ∧ G a = v}

/-- Definition 3.1: `G` is an X-generator matrix with `k` logical rows. -/
def IsXGenerator (G : Fin m → ι → F) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ m ∧ LinearIndependent F G

/-- `v` is orthogonal (`Σ_i v_i w_i = 0`) to every vector of `W`. -/
def IsOrthTo (v : ι → F) (W : Submodule F (ι → F)) : Prop := ∀ w ∈ W, v ⬝ᵥ w = 0

/-- `W^⊥` as a subspace. -/
def orthSpace (W : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {v | IsOrthTo v W}
  zero_mem' := fun w _ => by simp
  add_mem' := fun {a b} ha hb w hw => by simp [add_dotProduct, ha w hw, hb w hw]
  smul_mem' := fun c v hv w hw => by simp [smul_dotProduct, hv w hw]

variable [DecidableEq F]

/-- Z-distance of the CSS code with X-stabilizer space `S` inside `L`:
`min{wt v : v ∈ S^⊥ \ L^⊥}` (`⊤` if empty). -/
def zDistanceOf (L S : Submodule F (ι → F)) : ℕ∞ :=
  ⨅ (v : ι → F) (_ : IsOrthTo v S) (_ : ¬ IsOrthTo v L), (hammingNorm v : ℕ∞)

/-- X-distance: `min{wt v : v ∈ L \ S}` (`⊤` if empty). -/
def xDistanceOf (L S : Submodule F (ι → F)) : ℕ∞ :=
  ⨅ (v : ι → F) (_ : v ∈ L) (_ : v ∉ S), (hammingNorm v : ℕ∞)

/-- The Z-distance of the protocol given by `G` with `k` logical rows (Proposition 3.2). -/
def zDistance (G : Fin m → ι → F) (k : ℕ) : ℕ∞ := zDistanceOf (rowSpace G) (stabSpace G k)

/-- The X-distance of the protocol given by `G` with `k` logical rows. -/
def xDistance (G : Fin m → ι → F) (k : ℕ) : ℕ∞ := xDistanceOf (rowSpace G) (stabSpace G k)

/-- Minimum distance of a classical code (`⊤` for the zero code). -/
def minDistance (C : Submodule F (ι → F)) : ℕ∞ :=
  ⨅ (c : ι → F) (_ : c ∈ C) (_ : c ≠ 0), (hammingNorm c : ℕ∞)

/-- Three-orthogonality (Eqs. (40), (67)): for all rows `a, b, c` (repetitions allowed),
`Σ_i g_{ai} g_{bi} g_{ci} = 1` if `a = b = c` is a logical row and `0` otherwise. -/
def ThreeOrth (G : Fin m → ι → F) (k : ℕ) : Prop :=
  ∀ a b c : Fin m, ∑ i, G a i * G b i * G c i = if a = b ∧ b = c ∧ a.val < k then 1 else 0

/-- Twisted three-orthogonality w.r.t. `(Γ, τ)` (Eq. (42)):
`Σ_i Γ_i g_{ai}^4 g_{bi}^2 g_{ci} = τ_a` if `a = b = c < k` and `0` otherwise. -/
def TwistedTriorth (Γ : ι → F) (τ : Fin m → F) (G : Fin m → ι → F) (k : ℕ) : Prop :=
  ∀ a b c : Fin m, ∑ i, Γ i * G a i ^ 4 * G b i ^ 2 * G c i =
    if a = b ∧ b = c ∧ a.val < k then τ a else 0

/-- Eq. (41): twisted three-orthogonality with `Γ = 1`, `τ = 1`. -/
def Eq41 (G : Fin m → ι → F) (k : ℕ) : Prop := TwistedTriorth (fun _ => 1) (fun _ => 1) G k

/-- Twisted `s`-orthogonality (Eq. (63)): for every `(a_1,…,a_s)`,
`Σ_i Π_j g_{a_j,i}^{2^{j-1}} = 1` if all `a_j` are equal to one logical row, `0` otherwise. -/
def TwistedSOrth (s : ℕ) (G : Fin m → ι → F) (k : ℕ) : Prop :=
  ∀ a : Fin s → Fin m, ∑ i, ∏ j : Fin s, G (a j) i ^ (2 ^ j.val) =
    if (∀ j j', a j = a j') ∧ (∀ j, (a j).val < k) then 1 else 0

/-- `Λ_Γ(x, y, z) = Σ_i Γ_i x_i^{e₀} y_i^{e₁} z_i^{e₂}` (Eq. (108), `λ = x^{e₀}y^{e₁}z^{e₂}`). -/
def lambdaForm (e : Fin 3 → ℕ) (Γ : ι → F) (x y z : ι → F) : F :=
  ∑ i, Γ i * x i ^ e 0 * y i ^ e 1 * z i ^ e 2

/-- A space is `Λ_Γ`-orthogonal (Eq. (109)). -/
def IsLambdaOrth (e : Fin 3 → ℕ) (Γ : ι → F) (C : Submodule F (ι → F)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, lambdaForm e Γ x y z = 0

/-- The codeword `Σ_a z_a g_a`. -/
def codeword (G : Fin m → ι → F) (z : Fin m → F) : ι → F := ∑ a, z a • G a

/-- The logical part `Σ_{a<k} u_a g_a`. -/
def logicalWord (G : Fin m → ι → F) (k : ℕ) (u : Fin m → F) : ι → F :=
  ∑ a, if a.val < k then u a • G a else 0

end Classical

section Quantum

variable {s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Galois-qudit state vectors on the qudits `ι` (computational basis `ι → F_{2^s}`). -/
abbrev QuditVec (s : ℕ) (ι : Type*) := (ι → BinField s) → ℂ

/-- Galois-qudit operators. -/
abbrev QuditOp (s : ℕ) (ι : Type*) := Matrix (ι → BinField s) (ι → BinField s) ℂ

/-- The basis state `|x⟩`. -/
def ket (x : ι → BinField s) : QuditVec s ι := fun y => if y = x then 1 else 0

open Classical in
/-- Code state `|ū⟩ = Σ_{g ∈ 𝒢₀} |Σ_{a<k} u_a g_a + g⟩` (only `u_a`, `a < k`, matter). -/
def codeState (G : Fin m → ι → BinField s) (k : ℕ) (u : Fin m → BinField s) : QuditVec s ι :=
  fun x => if x - logicalWord G k u ∈ stabSpace G k then 1 else 0

/-- The CSS code space `Q(G)`: the span of the code states. -/
def codeSpace (G : Fin m → ι → BinField s) (k : ℕ) : Submodule ℂ (QuditVec s ι) :=
  Submodule.span ℂ (Set.range (codeState G k))

/-- Galois-qudit Pauli `X(v)|x⟩ = |x + v⟩`. -/
def quditX (v : ι → BinField s) : QuditOp s ι := Matrix.of fun x y => if x = y + v then 1 else 0

/-- Galois-qudit Pauli `Z(v)|x⟩ = (-1)^{tr(v·x)}|x⟩`. -/
def quditZ (v : ι → BinField s) : QuditOp s ι := Matrix.diagonal fun x => sgn (tr (v ⬝ᵥ x))

/-- Quantum Z-distance of `Q(G)`: least weight of a `Z(v)` that preserves `Q(G)` and does not act
on it as a scalar (`⊤` if none). -/
def quantumZDistance (G : Fin m → ι → BinField s) (k : ℕ) : ℕ∞ :=
  ⨅ (v : ι → BinField s) (_ : ∀ ψ ∈ codeSpace G k, quditZ v *ᵥ ψ ∈ codeSpace G k)
    (_ : ¬ ∃ c : ℂ, ∀ ψ ∈ codeSpace G k, quditZ v *ᵥ ψ = c • ψ), (hammingNorm v : ℕ∞)

/-- Transversal diagonal gate `⊗_i D_i`, `D_i|γ⟩ = φ_i(γ)|γ⟩`. -/
def transversalDiag (φ : ι → BinField s → ℂ) : QuditOp s ι :=
  Matrix.diagonal fun x => ∏ i, φ i (x i)

/-- The encoding isometry of Prop. C.4: `E|u⟩ = |Σ_a u_a g_a⟩` from `m` qudits to the qudits `ι`. -/
def encodeIso (G : Fin m → ι → BinField s) : Matrix (ι → BinField s) (Fin m → BinField s) ℂ :=
  Matrix.of fun x u => if x = codeword G u then 1 else 0

/-- `U_7^β[g] = Σ_u (-1)^{tr(β (Σ_a g_a u_a)^7)} |u⟩⟨u|` on `m` qudits (Eq. (165)). -/
def u7Col (β : BinField s) (g : Fin m → BinField s) : QuditOp s (Fin m) :=
  Matrix.diagonal fun u => sgn (tr (β * (∑ a, g a * u a) ^ 7))

/-- The `Z`-type error `Z^e[g] = Σ_u (-1)^{tr(e Σ_a g_a u_a)} |u⟩⟨u|` on `m` qudits. -/
def zCol (e : BinField s) (g : Fin m → BinField s) : QuditOp s (Fin m) :=
  Matrix.diagonal fun u => sgn (tr (e * ∑ a, g a * u a))

end Quantum

end GongMSD


