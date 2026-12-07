-- Prove2me | Definitions.hex_bd.hex_90.Def_CoupledLayerProduct_Basic
-- name    : CoupledLayerProduct_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:19.377483+00:00
-- url     : https://prove2.me/theorems/bd90c0b7-58f8-53df-aa39-797806606a07
-- title:
--   CSS codes, Pauli operators modulo phase, code switching, metachecks, logicals and weights
-- statement:
--   A **CSS code** $A\xrightarrow{\delta_X}Q\xrightarrow{\delta_Z}B$ over $\mathbb F_2$ consists of finite sets $A$ (X-checks), $Q$ (qubits) and $B$ (Z-checks) and $\mathbb F_2$-linear maps $\delta_X:\mathbb F_2^A\to\mathbb F_2^Q$, $\delta_Z:\mathbb F_2^Q\to\mathbb F_2^B$ with $\delta_Z\delta_X=0$ (the stabilizers commute). For $a\in A$, "$q\in a$" means that $q$ appears in $\delta_X(a)$, and "$a\ni q$" ranges over the X-checks containing $q$; likewise for Z-checks. Any of the three sets may be empty, so classical codes are included.
--
--   **Pauli operators modulo phase** on a finite qubit set $\Omega$ are pairs $(x,z)\in\mathbb F_2^\Omega\times\mathbb F_2^\Omega$ standing for $\prod_iX_i^{x_i}\prod_iZ_i^{z_i}$; the product of operators is the sum of pairs, and two operators commute exactly when the symplectic form
--   $$\omega\big((x,z),(x',z')\big)=\sum_i\big(x_iz'_i+z_ix'_i\big)$$
--   vanishes. $X(v)=(v,0)$ and $Z(v)=(0,v)$.
--
--   1. **Code switching.** Starting from a stabilizer group $\mathcal S_0$ and measuring a set $M$ of mutually commuting operators, the resulting stabilizer group is
--   $$\operatorname{switch}(\mathcal S_0,M)=\langle M\rangle+\{s\in\mathcal S_0:\omega(s,m)=0\ \text{for all } m\in M\},$$
--   the measured operators together with the elements of $\mathcal S_0$ that commute with all of them.
--   2. The **weight** of a Pauli operator is the number of qubits on which it acts nontrivially.
--   3. An **X-metacheck** is a vector $r\in\ker\delta_X\subseteq\mathbb F_2^A$ (a set of X-checks whose product is the identity); a **Z-metacheck** is $m\in\ker\delta_Z^{T}\subseteq\mathbb F_2^B$.
--   4. An **X-logical operator** is $X(x)$ with $x\in\ker\delta_Z$ (commuting with all Z-stabilizers, stabilizers included); a **Z-logical operator** is $Z(z)$ with $z\in\ker\delta_X^{T}$.
--   5. A code has **weight at most $w$** if every check acts on at most $w$ qubits and every qubit lies in at most $w$ X-checks and in at most $w$ Z-checks.
--
--   These are the objects in which every statement of the mission is phrased.
--
--   **Formalization Note** A CSS code is a structure `CSSCode A Q B` holding the incidence coefficients `hX a q` (coefficient of $q$ in $\delta_X(a)$) and `hZ b q` (coefficient of $b$ in $\delta_Z(q)$) in `ZMod 2` and the condition $\sum_q hX(a,q)\,hZ(b,q)=0$. Pauli operators are `Pauli Ω := (Ω → ZMod 2) × (Ω → ZMod 2)`; groups are `Submodule (ZMod 2) (Pauli Ω)`.
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Construction of Quantum Product Codes, arXiv:2603.08711v2, main text p. 1-2 (PDF 1-2: CSS codes as cochain complexes, incidence notation, code switching); Supplementary Material Definitions 1-2, SM pp. 1-2 (PDF 6-7: metachecks); SM p. 19 (PDF 24: logical operators); SM p. 24 (PDF 29: code switching)

import Mathlib

/-!
Finite CSS codes over `𝔽₂`, Pauli operators modulo phase, the symplectic (commutation) form,
code switching, Pauli weight, metachecks, logical operators and the weight of a code
(Zhang, Wei, Tantivasadakarn, *Coupled-Layer Construction of Quantum Product Codes*,
arXiv:2603.08711v2, main text p. 1–2 (PDF 1–2); Supplementary Material Definitions 1–2,
SM pp. 1–2 (PDF 6–7)).
-/

namespace CoupledLayerProduct

/-- A finite CSS code `A --δ_X--> Q --δ_Z--> B` over `𝔽₂` (arXiv:2603.08711v2, p. 1, PDF 1;
Definition 1, SM p. 1, PDF 6): `A` indexes the X-checks, `Q` the qubits, `B` the Z-checks.

* `hX a q` is the coefficient of the qubit `q` in `δ_X(a)`; `q ∈ a` means `hX a q = 1`,
  and `a ∋ q` (the X-checks containing `q`, i.e. the generators in `δ_Xᵀ(q)`) means the same.
* `hZ b q` is the coefficient of the Z-check `b` in `δ_Z(q)`; `q ∈ b` / `b ∋ q` means `hZ b q = 1`.
* `comm` is `δ_Z ∘ δ_X = 0`: every X-check and every Z-check overlap on an even number of qubits
  (the stabilizers commute).

Any of `A`, `Q`, `B` may be empty; in particular a classical code (no X-checks or no Z-checks,
Definition 4) is a CSS code. -/
structure CSSCode (A Q B : Type*) [Fintype Q] where
  /-- coefficient of the qubit `q` in `δ_X(a)` -/
  hX : A → Q → ZMod 2
  /-- coefficient of the Z-check `b` in `δ_Z(q)` -/
  hZ : B → Q → ZMod 2
  /-- `δ_Z δ_X = 0` -/
  comm : ∀ a b, ∑ q, hX a q * hZ b q = 0

/-- Pauli operators on the qubit set `Ω`, modulo phase: a pair `(x, z)` stands for
`∏_i X_i^{x_i} ∏_i Z_i^{z_i}`. The product of Pauli operators is the sum of pairs, so a
stabilizer group modulo phase is an `𝔽₂`-subspace. -/
abbrev Pauli (Ω : Type*) := (Ω → ZMod 2) × (Ω → ZMod 2)

/-- The X-type Pauli operator `∏_i X_i^{v_i}`. -/
def Xop {Ω : Type*} (v : Ω → ZMod 2) : Pauli Ω := (v, 0)

/-- The Z-type Pauli operator `∏_i Z_i^{v_i}`. -/
def Zop {Ω : Type*} (v : Ω → ZMod 2) : Pauli Ω := (0, v)

/-- The symplectic form: `symp P P' = 0` exactly when the Pauli operators `P` and `P'` commute. -/
def symp {Ω : Type*} [Fintype Ω] (P P' : Pauli Ω) : ZMod 2 :=
  ∑ i, (P.1 i * P'.2 i + P.2 i * P'.1 i)

lemma symp_add_left {Ω : Type*} [Fintype Ω] (P P' R : Pauli Ω) :
    symp (P + P') R = symp P R + symp P' R := by
  unfold symp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

lemma symp_smul_left {Ω : Type*} [Fintype Ω] (c : ZMod 2) (P R : Pauli Ω) :
    symp (c • P) R = c * symp P R := by
  unfold symp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

/-- The elements of the stabilizer group `S0` that commute with every element of `M`. -/
def commutantIn {Ω : Type*} [Fintype Ω] (S0 : Submodule (ZMod 2) (Pauli Ω))
    (M : Set (Pauli Ω)) : Submodule (ZMod 2) (Pauli Ω) where
  carrier := {s | s ∈ S0 ∧ ∀ m ∈ M, symp s m = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨S0.add_mem ha hb, fun m hm => by rw [symp_add_left, ha' m hm, hb' m hm, add_zero]⟩
  zero_mem' := by
    refine ⟨S0.zero_mem, fun m _ => ?_⟩
    have h := symp_smul_left 0 0 m
    rw [zero_smul, zero_mul] at h
    exact h
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨S0.smul_mem c ha, fun m hm => by rw [symp_smul_left, ha' m hm, mul_zero]⟩

/-- **Code switching** (arXiv:2603.08711v2, main text p. 2, PDF 2; SM p. 24, PDF 29): starting
from the stabilizer group `S0` and measuring a set `M` of mutually commuting Pauli operators, the
resulting stabilizer group (modulo phase) is generated by `M` together with the elements of `S0`
that commute with every element of `M` ("keeping terms that commute"). -/
def codeSwitch {Ω : Type*} [Fintype Ω] (S0 : Submodule (ZMod 2) (Pauli Ω))
    (M : Set (Pauli Ω)) : Submodule (ZMod 2) (Pauli Ω) :=
  Submodule.span (ZMod 2) M ⊔ commutantIn S0 M

/-- The weight of a Pauli operator: the number of qubits on which it acts nontrivially. -/
def weight {Ω : Type*} [Fintype Ω] (P : Pauli Ω) : ℕ :=
  (Finset.univ.filter (fun i => P.1 i ≠ 0 ∨ P.2 i ≠ 0)).card

section CodeNotions

variable {A Q B : Type*} [Fintype A] [Fintype Q] [Fintype B]

/-- An **X-metacheck** of a CSS code (Definition 2, SM p. 2, PDF 7): a vector `r ∈ 𝔽₂^A` in
`Ker δ_X`, i.e. a set of X-checks whose product is the identity. -/
def IsXMetacheck (C : CSSCode A Q B) (r : A → ZMod 2) : Prop :=
  ∀ q, ∑ a, r a * C.hX a q = 0

/-- A **Z-metacheck** of a CSS code (Definition 2, SM p. 2, PDF 7): a vector `m ∈ 𝔽₂^B` in
`Ker δ_Zᵀ`, i.e. a set of Z-checks whose product is the identity. -/
def IsZMetacheck (C : CSSCode A Q B) (m : B → ZMod 2) : Prop :=
  ∀ q, ∑ b, m b * C.hZ b q = 0

/-- An **X-logical operator** (stabilizers included): an X-operator `X(x)` commuting with every
Z-stabilizer, i.e. `x ∈ Ker δ_Z` (SM p. 19, PDF 24). -/
def IsXLogical (C : CSSCode A Q B) (x : Q → ZMod 2) : Prop :=
  ∀ b, ∑ q, C.hZ b q * x q = 0

/-- A **Z-logical operator** (stabilizers included): a Z-operator `Z(z)` commuting with every
X-stabilizer, i.e. `z ∈ Ker δ_Xᵀ` (SM p. 19, PDF 24). -/
def IsZLogical (C : CSSCode A Q B) (z : Q → ZMod 2) : Prop :=
  ∀ a, ∑ q, C.hX a q * z q = 0

/-- A CSS code **of weight at most `w`** (qLDPC with parameter `w`): every X-check and every
Z-check acts on at most `w` qubits, and every qubit lies in at most `w` X-checks and in at most
`w` Z-checks. -/
def HasWeightAtMost (C : CSSCode A Q B) (w : ℕ) : Prop :=
  (∀ a, (Finset.univ.filter (fun q => C.hX a q ≠ 0)).card ≤ w) ∧
  (∀ b, (Finset.univ.filter (fun q => C.hZ b q ≠ 0)).card ≤ w) ∧
  (∀ q, (Finset.univ.filter (fun a => C.hX a q ≠ 0)).card ≤ w) ∧
  (∀ q, (Finset.univ.filter (fun b => C.hZ b q ≠ 0)).card ≤ w)

end CodeNotions

end CoupledLayerProduct


