-- Prove2me | Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace
-- name    : GaloisQudits_Review_FieldTrace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:16.598812+00:00
-- url     : https://prove2.me/theorems/4a88a7e6-94a8-58fc-8d24-f2220f4da9ba
-- title:
--   Binary extension fields: trace map, sign character, basis decompositions and dual bases
-- statement:
--   Let $\mathbb F_q$ be a finite field of order $q=2^s$, viewed as an $s$-dimensional vector space over $\mathbb F_2$.
--
--   1. **Trace map.** $\operatorname{tr}:\mathbb F_q\to\mathbb F_2$ is the field trace of $\mathbb F_q$ over $\mathbb F_2$. The paper writes it as
--   $$\operatorname{tr}(\eta)=\eta+\eta^2+\eta^4+\cdots+\eta^{2^{s-1}},$$
--   and this sum is recorded separately as $\mathrm{traceSum}(\eta)\in\mathbb F_q$. That the two agree is a milestone of the mission.
--   2. **Sign character.** $\chi(x)=(-1)^{\operatorname{tr}(x)}\in\{\pm1\}\subset\mathbb C$.
--   3. **Basis decomposition.** For an $\mathbb F_2$-basis $B=(\eta_i)_{i<s}$ of $\mathbb F_q$, $D_B:\mathbb F_q\to\mathbb F_2^s$ sends $\eta=\sum_i c_i\eta_i$ to $(c_i)_i$.
--   4. **Dual basis.** $B^*=(\mu_j)_{j<s}$ is the dual basis of $B$ for the trace form $(x,y)\mapsto\operatorname{tr}(xy)$, i.e. the basis with $\operatorname{tr}(\eta_i\mu_j)=\delta_{ij}$. $B$ is **self-dual** if $\operatorname{tr}(\eta_i\eta_j)=\delta_{ij}$.
--   5. **Several qudits.** For a collection $\mathbf B=(B_i)_{i<n}$ of bases, $D_{\mathbf B}:\mathbb F_q^n\to\mathbb F_2^{ns}$ is $v\mapsto\bigoplus_i D_{B_i}(v_i)$, and $\mathbf B^*=(B_i^*)_i$.
--
--   These are the arithmetic ingredients of Galois qudits (Sec. 2) and of the qudit-to-qubit maps (Sec. 3).
--
--   **Formalization Note** $\mathbb F_q$ is any finite field `F` carrying an $\mathbb F_2$-algebra structure (`Algebra (ZMod 2) F`). These are exactly the binary extension fields $\mathbb F_{2^s}$, with $s=\dim_{\mathbb F_2}\mathbb F_q\ge1$. $\operatorname{tr}$ is `Algebra.trace (ZMod 2) F`. The dual basis is Mathlib's dual basis for the trace form, which is nondegenerate because $\mathbb F_q/\mathbb F_2$ is separable. The $ns$ bits of $D_{\mathbf B}$ are indexed by $(i,j)\in\{0..n-1\}\times\{0..s-1\}$: qudit $i$, bit $j$, so the qubits form $n$ blocks of $s$.
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Sec. 2.1, Eqs. (7)-(9), p. 4; Sec. 3.1, Eqs. (48)-(50), (53), (55), p. 11-12; Eqs. (76)-(77), p. 14

import Mathlib

set_option autoImplicit false

namespace GaloisQudits.Review

/-! Finite fields of characteristic 2, the trace map, the sign character `(-1)^{tr(·)}`,
basis decompositions `D_B` and trace-dual bases (Wills, *A Review of Galois Qudits*,
arXiv:2605.18981v1, Sec. 2.1, Eqs. (7)-(9), and Sec. 3.1, Eqs. (48)-(50), (53), (55), (76)-(77)).

Throughout, `F` is a finite field with an `F₂ = ZMod 2`-algebra structure, i.e. a binary extension
field `F_q`, `q = 2^s`, with `s = finrank F₂ F ≥ 1` (Sec. 2.1, p. 3). -/

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

/-- The **trace map** `tr : F_q → F₂` (Eq. (9), p. 4), as the `F₂`-valued field trace
`Algebra.trace F₂ F_q`. That it agrees with the sum `η + η² + ⋯ + η^{2^{s-1}}` of Eq. (9) is a
milestone (`traceSum` below). -/
noncomputable def tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F

/-- The right-hand side of Eq. (9), `η + η² + η⁴ + ⋯ + η^{2^{s-1}}`, computed in `F_q`,
with `s = finrank F₂ F_q`. -/
noncomputable def traceSum (η : F) : F :=
  ∑ i ∈ Finset.range (Module.finrank (ZMod 2) F), η ^ (2 ^ i)

/-- The sign `(-1)^{tr(x)} ∈ ℂ`, equal to `1` when `tr x = 0` and `-1` when `tr x = 1`. -/
noncomputable def chi (x : F) : ℂ := if tr F x = 0 then 1 else -1

variable {F}

/-- The **basis decomposition map** `D_B : F_q → F₂^s`, `η = ∑ cᵢ ηᵢ ↦ (cᵢ)ᵢ`
(Eqs. (48)-(50), p. 11) for an `F₂`-basis `B = (ηᵢ)_{i<s}` of `F_q`. -/
noncomputable def DB {s : ℕ} (B : Module.Basis (Fin s) (ZMod 2) F) : F →ₗ[ZMod 2] (Fin s → ZMod 2) :=
  (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin s)).toLinearMap ∘ₗ B.repr.toLinearMap

/-- The **trace-dual basis** `B*` of an `F₂`-basis `B` of `F_q` (Eq. (53), p. 12): the basis
`(μ_j)` with `tr(ηᵢ μⱼ) = δᵢⱼ`, the dual basis for the (nondegenerate) trace form. -/
noncomputable def dualBasis {s : ℕ} (B : Module.Basis (Fin s) (ZMod 2) F) :
    Module.Basis (Fin s) (ZMod 2) F :=
  (Algebra.traceForm (ZMod 2) F).dualBasis (traceForm_nondegenerate (ZMod 2) F) B

/-- A basis `B = (ηᵢ)` is **self-dual** if `tr(ηᵢ ηⱼ) = δᵢⱼ` (Eq. (55), p. 12). -/
def IsSelfDual {s : ℕ} (B : Module.Basis (Fin s) (ZMod 2) F) : Prop :=
  ∀ i j, tr F (B i * B j) = if i = j then 1 else 0

/-- The `n`-qudit decomposition map `D_𝐁 : F_q^n → F₂^{ns}`, `v ↦ ⊕ᵢ D_{Bᵢ}(vᵢ)`
(Eqs. (76)-(77), p. 14) for a collection `𝐁 = (Bᵢ)_{i<n}` of bases. The `ns` bits are indexed by
`Fin n × Fin s` (qudit `i`, bit `j`): `n` blocks of `s` qubits. -/
noncomputable def DBvec {n s : ℕ} (B : Fin n → Module.Basis (Fin s) (ZMod 2) F) :
    (Fin n → F) →ₗ[ZMod 2] (Fin n × Fin s → ZMod 2) :=
  LinearMap.pi fun p => (LinearMap.proj p.2) ∘ₗ (DB (B p.1)) ∘ₗ (LinearMap.proj p.1)

/-- The collection of dual bases `𝐁* = (Bᵢ*)ᵢ` (p. 14). -/
noncomputable def dualColl {n s : ℕ} (B : Fin n → Module.Basis (Fin s) (ZMod 2) F) :
    Fin n → Module.Basis (Fin s) (ZMod 2) F :=
  fun i => dualBasis (B i)

end GaloisQudits.Review


