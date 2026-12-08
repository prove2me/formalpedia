-- Prove2me | Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct
-- name    : ChainMapHierarchy_CupProduct
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:43.934581+00:00
-- url     : https://prove2.me/theorems/0c4fe3a3-94dd-5e19-8aff-6e829bfdbbfa
-- title:
--   Bilinear cochain products, cup products, cohomology invariants $I_M$, the integrated Leibniz rule, copy-cup gates, $\smile_\Delta$, the invariant tensor $\hat I_M$ and the cap product
-- statement:
--   For a based binary complex $C$ (cochains $C^p$, $d=\partial^{\mathsf T}$):
--   * a **bilinear cochain product** maps $C^p\times C^q$ into $C^{p+q}$; a **cup product** (Definition V.1) also satisfies $d(a\smile b)=da\smile b+a\smile db$ (no associativity);
--   * $I_M(\{a_j\})=\int_Ma_1\smile(a_2\smile(\cdots\smile a_\ell))$ (Eqs. (239)-(240)); the $\ell$-fold **integrated Leibniz rule** (Eq. (243));
--   * **input/output sparsity** in degrees $p,q$ with bound $s$ (Definition V.1);
--   * the **copy-cup gate** $U^\smile_{C^{\ell-1}Z}[M]=\prod_{e_1,\dots,e_\ell\in B(C^k)}(-1)^{n^{(1)}_{e_1}\cdots n^{(\ell)}_{e_\ell}I_M(\{e_i\})}$ on $\ell$ blocks of $C[-k]$ (Eq. (244)) and the logical states $|\Psi_{\gamma_1,\dots,\gamma_\ell}\rangle$ (Eq. (245));
--   * $a\smile_\Delta b=\Delta_{p+q}(a\otimes b)$ for a chain $\Delta$ of $[C^\bullet\otimes C^\bullet,C^\bullet]$ (Eq. (251)); the **invariant tensor** $\hat I_M=\sum I_M(\{x_{p_j}\})x_{p_1}\otimes\cdots\otimes x_{p_\ell}$ in $C_\bullet^{\otimes\ell}$ (Eq. (258));
--   * the **cap product** $b_p\frown a_q=\sum_{x\in B(C_{p-q})}(\int_{b_p}a_q\smile x)\,x$ (Definition C.1).
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Definition V.1, Eqs. (239)-(258), Definition C.1, pp. 47-53, 63

import Mathlib
import Definitions.hex_49.hex_96.Def_ChainMapHierarchy_CSSCode

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# Cup products, cohomology invariants, copy-cup gates and the cap product

arXiv:2609.02999v1, Definition V.1 (p. 47), Eqs. (239)-(240), (243)-(245) (pp. 49-50),
(251)-(252), (258) (pp. 51-53), Definition C.1 (p. 63).

All complexes are binary. Cochains of `C` are vectors on its basis (dual basis); `C^p` is the
`p`-cochains and `d = ∂ᵀ` raises the degree by one.
* A bilinear cochain product maps `C^p × C^q` into `C^{p+q}`; a cup product (Definition V.1) is a
  bilinear cochain product with the Leibniz rule `d(a ⌣ b) = da ⌣ b + a ⌣ db` (no associativity,
  footnote 9).
* `invariant P n a M = ∫_M a_1 ⌣ (a_2 ⌣ (⋯ ⌣ a_ℓ))` (Eqs. (239)-(240)), `ℓ = n + 1`, right-nested.
-/

open BasedComplex

/-- A bilinear cochain product on `C` (`C^p × C^q → C^{p+q}`), as in Lemma V.7. -/
structure CochainProduct (C : F2Complex) where
  /-- the product `a ⌣ b` -/
  mul : (C.ι → ZMod 2) →ₗ[ZMod 2] (C.ι → ZMod 2) →ₗ[ZMod 2] (C.ι → ZMod 2)
  /-- `C^p ⌣ C^q ⊆ C^{p+q}` -/
  deg_mul : ∀ (p q : ℤ) (a b : C.ι → ZMod 2),
    a ∈ C.degSubmodule p → b ∈ C.degSubmodule q → mul a b ∈ C.degSubmodule (p + q)

/-- A cup product on `C` (Definition V.1): a bilinear cochain product satisfying the Leibniz rule
`d(a ⌣ b) = da ⌣ b + a ⌣ db` (Eq. (227)). -/
structure CupProduct (C : F2Complex) extends CochainProduct C where
  /-- the Leibniz rule (Eq. (227)) -/
  leibniz : ∀ a b, C.cobdMap (mul a b) = mul (C.cobdMap a) b + mul a (C.cobdMap b)

/-- The right-nested product `a_1 ⌣ (a_2 ⌣ (⋯ ⌣ a_ℓ))` of `ℓ = n + 1` cochains (Eq. (239)). -/
def nestCup {C : F2Complex} (P : CochainProduct C) : (n : ℕ) → (Fin (n + 1) → C.ι → ZMod 2) →
    C.ι → ZMod 2
  | 0, a => a 0
  | n + 1, a => P.mul (a 0) (nestCup P n (Fin.tail a))

/-- The cohomology invariant `I_M({a_j}) = ∫_M a_1 ⌣ (a_2 ⌣ (⋯ ⌣ a_ℓ))` (Eqs. (239)-(240)): the
evaluation of the nested product on the chain `M`. -/
def invariant {C : F2Complex} (P : CochainProduct C) (n : ℕ) (a : Fin (n + 1) → C.ι → ZMod 2)
    (M : C.ι → ZMod 2) : ZMod 2 :=
  C.pair (nestCup P n a) M

/-- The `ℓ`-fold integrated Leibniz rule (Eq. (243)) with respect to `M`: for all cochains
`a_j ∈ C^{p_j}` with `Σ p_j = ℓ - 1`, `Σ_k ∫_M a_1 ⌣ (⋯ ⌣ d a_k ⌣ (⋯ ⌣ a_ℓ)) = 0`. -/
def IntegratedLeibniz {C : F2Complex} (P : CochainProduct C) (n : ℕ) (M : C.ι → ZMod 2) : Prop :=
  ∀ (p : Fin (n + 1) → ℤ) (a : Fin (n + 1) → C.ι → ZMod 2),
    (∀ j, a j ∈ C.degSubmodule (p j)) → ∑ j, p j = (n : ℤ) →
      ∑ k, invariant P n (Function.update a k (C.cobdMap (a k))) M = 0

/-- The code `C[-k]` of Theorem V.3: the qubits are placed on `B(C^k)` (degree `k` moved to
degree `0`). -/
abbrev cupCode (C : F2Complex) (k : ℤ) : F2Complex := C.shift (-k)

/-- The copy-cup gate `U^⌣_{C^{ℓ-1}Z}[M] = ∏_{e_1,…,e_ℓ ∈ B(C^k)} (-1)^{n^{(1)}_{e_1} ⋯ n^{(ℓ)}_{e_ℓ}
I_M({e_i})}` of Eq. (244) on `ℓ = n + 1` blocks of the code `C[-k]` (`k = 1` in Eq. (244)). -/
def copyCupGate (C : F2Complex) (P : CochainProduct C) (n : ℕ) (k : ℤ) (M : C.ι → ZMod 2) :
    Op (JQ fun _ : Fin (n + 1) => cupCode C k) :=
  phaseOp fun y => ∑ e : (Fin (n + 1) → (cupCode C k).Qubit),
    invariant P n (fun j => C.basisVec (e j).1) M * ∏ j, y ⟨j, e j⟩

/-- The logical basis state `|Ψ_{γ_1,…,γ_ℓ}⟩` of Eq. (245) (unnormalized) on `ℓ` blocks of the code
`C[-k]`, for `k`-cochains `γ_j`: amplitude `1` on the configurations whose block `j` lies in
`γ_j + im d`, `0` elsewhere. -/
def cupState (C : F2Complex) (n : ℕ) (k : ℤ) (γ : Fin (n + 1) → C.ι → ZMod 2) :
    State (JQ fun _ : Fin (n + 1) => cupCode C k) :=
  fun y => ∏ j, if (fun x : C.ι => (cupCode C k).ofQ (fun q => y ⟨j, q⟩) x - γ j x) ∈ C.coboundaries k
    then 1 else 0

/-- `⌣` is input sparse in degrees `p` and `q` with bound `s` (Definition V.1): for every
`x_p ∈ B(C^p)` at most `s` elements `x_q ∈ B(C^q)` have `x_p ⌣ x_q ≠ 0`, and vice versa. -/
def InputSparse {C : F2Complex} (P : CochainProduct C) (p q : ℤ) (s : ℕ) : Prop :=
  (∀ xp, C.deg xp = p → (Finset.univ.filter fun xq =>
      C.deg xq = q ∧ P.mul (C.basisVec xp) (C.basisVec xq) ≠ 0).card ≤ s) ∧
    (∀ xq, C.deg xq = q → (Finset.univ.filter fun xp =>
      C.deg xp = p ∧ P.mul (C.basisVec xp) (C.basisVec xq) ≠ 0).card ≤ s)

/-- `⌣` is output sparse in degrees `p` and `q` with bound `s` (Definition V.1): every
`x_p ⌣ x_q` has support of size at most `s`, and every `x_{p+q} ∈ B(C^{p+q})` lies in the support
of `x_p ⌣ x_q` for at most `s` pairs. -/
def OutputSparse {C : F2Complex} (P : CochainProduct C) (p q : ℤ) (s : ℕ) : Prop :=
  (∀ xp xq, C.deg xp = p → C.deg xq = q →
      (Finset.univ.filter fun x => P.mul (C.basisVec xp) (C.basisVec xq) x ≠ 0).card ≤ s) ∧
    (∀ x, C.deg x = p + q → (Finset.univ.filter fun pr : C.ι × C.ι =>
      C.deg pr.1 = p ∧ C.deg pr.2 = q ∧ P.mul (C.basisVec pr.1) (C.basisVec pr.2) x ≠ 0).card ≤ s)

/-- The tensor product `a ⊗ b` of two cochains, as a cochain of `C^• ⊗ C^•`. -/
def tensorVec (C : F2Complex) (a b : C.ι → ZMod 2) : C.ι × C.ι → ZMod 2 :=
  fun pr => a pr.1 * b pr.2

/-- The cochain product `a ⌣_Δ b = Δ_{p+q}(a ⊗ b)` of Eq. (251) for a chain `Δ` of
`[C^• ⊗ C^•, C^•]`. -/
def cupDelta (C : F2Complex) (Δ : (ihom (tensor C.dual C.dual) C.dual).ι → ZMod 2)
    (a b : C.ι → ZMod 2) : C.ι → ZMod 2 :=
  applyMap Δ (tensorVec C a b)

/-- The invariant tensor `Î_M = Σ_{p_1+⋯+p_ℓ=ℓ} Σ_{x_{p_j} ∈ B(C_{p_j})} I_M({x_{p_j}}) x_{p_1} ⊗ ⋯ ⊗
x_{p_ℓ}` of Eq. (258), a chain of the `ℓ`-fold tensor power `C_•^{⊗ℓ}`, `ℓ = n + 1`. -/
def invariantTensor {C : F2Complex} (P : CochainProduct C) (n : ℕ) (M : C.ι → ZMod 2) :
    (tensorPow C n).ι → ZMod 2 :=
  fun x => if ∑ j, C.deg (tensorTupleOf n (fun _ => C) x j) = ((n : ℤ) + 1) then
    invariant P n (fun j => C.basisVec (tensorTupleOf n (fun _ => C) x j)) M else 0

/-- The cap product `b_p ⌢ a_q = Σ_{x ∈ B(C_{p-q})} (∫_{b_p} a_q ⌣ x) x` of Definition C.1, for a
`p`-chain `b` and a `q`-cochain `a`. -/
def capProd {C : F2Complex} (P : CochainProduct C) (p q : ℤ) (b a : C.ι → ZMod 2) :
    C.ι → ZMod 2 :=
  fun x => if C.deg x = p - q then C.pair (P.mul a (C.basisVec x)) b else 0

end ChainMapHierarchy


