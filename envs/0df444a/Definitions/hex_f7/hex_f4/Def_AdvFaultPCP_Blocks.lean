-- Prove2me | Definitions.hex_f7.hex_f4.Def_AdvFaultPCP_Blocks
-- name    : AdvFaultPCP_Blocks
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:30.715032+00:00
-- url     : https://prove2.me/theorems/f7f40647-6413-5d4a-b91d-746495c6c886
-- title:
--   The three-block decorated codes $D_\alpha=\bigsqcup_{b\in[3]}(C_{\alpha,b},\mathrm{Enc},2^{[n]^u}|_{\ge\lambda_\alpha})$ of Theorem 4.1
-- statement:
--   Theorem 4.1, Equation (19) and the decorated codes $D_{\alpha,b}$, $D_\alpha$ (pp. 36-37).
--
--   For a code family $K\mapsto(C(K),\mathrm{Enc}_K)$, $K\subseteq[k]^u$, on $\mathbb F_q^{[n]^u}$ and $K_\alpha\subseteq K_{[3]}=K_1\sqcup K_2\sqcup K_3$: $C_{\alpha,b}=C(K_\alpha\cap K_b)$ if $K_\alpha\cap K_b\neq\emptyset$, the trivial length-0 code otherwise; $D_\alpha$ has codeword dits $(b,j)$ for the blocks with $K_\alpha\cap K_b\ne\emptyset$, messages on $K_\alpha$, and bad sets the subsets of one block of size $\ge\lambda_\alpha$ (Definition 2.23).
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Theorem 4.1, pp. 36-37

import Mathlib
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets

set_option autoImplicit false

/-!
# The three-block decorated codes `D_in`, `D_out` of Theorem 4.1

A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, *Classical Adversarial
Fault-Tolerance and PCPs*, arXiv:2608.16860v1, Theorem 4.1, Equation (19) and the decorated codes
`D_{α,b}`, `D_α = ⊔_{b ∈ [3]} D_{α,b}` (pp. 36-37).

Logical dits are `K_{[3]} = K_1 ⊔ K_2 ⊔ K_3`, `K_b = [k]^u`, written `Fin 3 × (Fin u → Fin k)`.
For `K_α ⊆ K_{[3]}`, `blockSet K_α b = K_α ∩ K_b` (as a subset of `[k]^u`). Given a code family
`K ↦ (C(K), Enc_K)` on `F^{[n]^u}`, `C_{α,b} = C(K_α ∩ K_b)` when `K_α ∩ K_b ≠ ∅` and the trivial
length-0 code otherwise (Equation (19)). `blockDCode` is `D_α = ⊔_b (C_{α,b}, Enc, 2^{[n]^u}|_{≥λ})`:
its codeword dits are the pairs `(b, j)`, `j ∈ [n]^u`, of the blocks with `K_α ∩ K_b ≠ ∅`; its
messages are words on `K_α`; a set is bad when it lies in one block and has size `≥ λ`
(the bad family of a disjoint union is the union of the blocks' families, Definition 2.23).
-/

noncomputable section

open Classical

namespace AdvFaultPCP

/-- `K_α ∩ K_b`, as a subset of `[k]^u`. -/
def blockSet {u k : ℕ} (K : Finset (Fin 3 × (Fin u → Fin k))) (b : Fin 3) :
    Finset (Fin u → Fin k) :=
  Finset.univ.filter (fun κ => (b, κ) ∈ K)

/-- `D_α = ⊔_{b ∈ [3]} (C_{α,b}, Enc_{C_{α,b}}, 2^{[n]^u}|_{≥λ})` (Theorem 4.1, p. 37). -/
def blockDCode {F : Type*} [Field F] {u n k : ℕ}
    (Code : Finset (Fin u → Fin k) → Submodule F ((Fin u → Fin n) → F))
    (Enc : ∀ K : Finset (Fin u → Fin k), (↥K → F) ≃ₗ[F] Code K) (Kα : Finset (Fin 3 × (Fin u → Fin k))) (lam : ℝ) :
    DCode F {p : Fin 3 × (Fin u → Fin n) // (blockSet Kα p.1).Nonempty} (↥Kα → F) :=
  ⟨fun x p => (Enc (blockSet Kα p.1.1)
      (fun κ => x ⟨(p.1.1, κ.1), (Finset.mem_filter.mp κ.2).2⟩) : (Fin u → Fin n) → F) p.1.2,
    {E | ∃ b : Fin 3, (∀ p ∈ E, p.1.1 = b) ∧ lam ≤ (E.card : ℝ)}⟩

end AdvFaultPCP


