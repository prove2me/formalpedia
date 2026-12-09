-- Prove2me | Definitions.hex_16.hex_52.Def_AdvFTQC_LargeAlphabet_FamilyD
-- name    : AdvFTQC_LargeAlphabet_FamilyD
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:01:23.658071+00:00
-- url     : https://prove2.me/theorems/1652f9bd-790a-5f03-89d0-b83eab2f9e4a
-- title:
--   The decorated codes $\mathcal D(q,u,n,k,\lambda_{\rm run})$ and their disjoint unions $D_1\sqcup D_2\sqcup D_3$ with logical qudits $K(D)\subseteq[3]\times[k]^u$ (Definition 6.4)
-- statement:
--   **Definition 6.4** (p. 66). $\mathcal D(q,u,n,k,\lambda_{\rm run})=\{(C(q,u,n,k,K),\mathrm{Enc}_{C(q,u,n,k,K)},2^{[n]^u}|_{\ge\lambda}) : K\subseteq[k]^u,\ \lambda\in\{\lambda_{\min},\lambda_{\max}\}\}$, and $K(D)=K$ for such $D$.
--
--   For $K_\alpha\subseteq K_{[3]}=[3]\times[k]^u$ let $K_{\alpha,b}=K_\alpha\cap K_b$ ($K_b=\{b\}\times[k]^u$). Given which of the three blocks are present and a threshold $\lambda_b$ per block, `famCode` is the decorated code $D_1\sqcup D_2\sqcup D_3$ (Definition 3.26) with
--   $D_b=(C(q,u,n,k,K_{\alpha,b}),\mathrm{Enc}_{C(q,u,n,k,K_{\alpha,b})},2^{[n]^u}|_{\ge\lambda_b})$ for a present block and $D_b=\emptyset$ otherwise; its logical qudits are $K_\alpha$ (the logical qudit $\kappa$ of block $b$ is $(b,\kappa)$). This is $D_{\rm in}$, $D_{\rm out}$ of Theorem 6.1 (blocks present iff $K_{\alpha,b}\ne\emptyset$) and the $D$ of Lemma 6.19.
--
--   **Formalization Note** The codes $C(q,u,n,k,K)$ are a parameter (Definition 6.9 gives `restrictCode C`; Theorem 6.1 asserts their existence). The trivial code $\emptyset$ ($n=k=0$) contributes nothing to a disjoint union, so the union is taken over the present blocks; the physical qudits are one copy of $[n]^u$ per present block. The codes are non-subsystem, so $\Gamma=\{1\}$ on the empty gauge register.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 6.4, p. 66; Theorem 6.1, p. 65; Lemma 6.19, p. 76

import Mathlib
import Definitions.hex_31.hex_35.Def_AdvFTQC_LargeAlphabet_RestrictedCode

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-!
# The decorated codes `D(q, u, n, k, λ_run)` and their disjoint unions

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 6.4 (p. 66), Theorem 6.1 (`D_in`, `D_out`, p. 65) and Lemma 6.19 (`K(D)`, p. 76).

**Formalization Note.**
* `D(q, u, n, k, λ_run) = {(C(q, u, n, k, K), Enc_{C(q,u,n,k,K)}, 2^{[n]^u}|_{≥λ}) : K ⊆ [k]^u,
  λ ∈ {λ_min, λ_max}}`; the codes `C(q, u, n, k, K)` are a parameter `Ccode` (Definition 6.9 gives
  `Ccode = restrictCode C`).
* The disjoint union `D_1 ⊔ D_2 ⊔ D_3` with `D_b = ∅` (the trivial code with `n = k = 0`) for absent
  blocks is the union over the present blocks only, which is the same decorated code up to the empty
  factors. The logical qudits of the union are labelled by `K(D) ⊆ [3] × [k]^u`; the logical qudit
  `κ` of block `b` is `(b, κ)`. The gauge register is empty and `Γ = {1}`.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Blocks

variable {u n k : ℕ}

/-- `K_{α,b} = K_α ∩ K_b` as a subset of `K_b = [k]^u`, for `K_α ⊆ K_{[3]} = [3] × [k]^u`. -/
def kBlock (Kα : Finset (Fin 3 × (Fin u → Fin k))) (b : Fin 3) : Finset (Fin u → Fin k) :=
  Finset.univ.filter fun κ => (b, κ) ∈ Kα

/-- `D_{α,b} ≠ ∅` exactly when `K_{α,b} ≠ ∅` (Theorem 6.1). -/
def presOf (Kα : Finset (Fin 3 × (Fin u → Fin k))) (b : Fin 3) : Bool :=
  decide (kBlock Kα b).Nonempty

/-- `K(D) = K(D_1) ⊔ K(D_2) ⊔ K(D_3) ⊆ [3] × [k]^u` for present blocks `pres b` with
`K(D_b) = Kb b` (Lemma 6.19). -/
def kOfBlocks (pres : Fin 3 → Bool) (Kb : Fin 3 → Finset (Fin u → Fin k)) :
    Finset (Fin 3 × (Fin u → Fin k)) :=
  Finset.univ.filter fun x => pres x.1 = true ∧ x.2 ∈ Kb x.1

/-- The logical qudit `κ ∈ K_{α,b}` of block `b` is the qudit `(b, κ) ∈ K_α`. -/
def blockToK (Kα : Finset (Fin 3 × (Fin u → Fin k))) (pres : Fin 3 → Bool) :
    (Σ b : {b // pres b = true}, ↥(kBlock Kα b.1)) → ↥Kα :=
  fun p => ⟨(p.1.1, p.2.1), (Finset.mem_filter.1 p.2.2).2⟩

/-- **The decorated code `D_1 ⊔ D_2 ⊔ D_3`** with `D_b = (C(q, u, n, k, K_{α,b}),
Enc_{C(q,u,n,k,K_{α,b})}, 2^{[n]^u}|_{≥λ_b})` for the present blocks `b` and `D_b = ∅` otherwise
(Definition 6.4, Theorem 6.1, Lemma 6.19), given the codes `C(q, u, n, k, K) = Ccode K`. Physical
qudits: one copy of `[n]^u` per present block; logical qudits: `K_α`; gauge register: empty. -/
noncomputable def famCode
    (Ccode : ∀ K : Finset (Fin u → Fin k), EncodedCode F (Fin u → Fin n) ↥K Empty)
    (pres : Fin 3 → Bool) (Kα : Finset (Fin 3 × (Fin u → Fin k))) (lam : Fin 3 → ℝ) :
    DecoratedCode F (Σ _ : {b // pres b = true}, Fin u → Fin n) ↥Kα
      (Σ _ : {b // pres b = true}, Empty) :=
  ⟨relabelEnc (unionEnc fun b : {b // pres b = true} => Ccode (kBlock Kα b.1)) (blockToK Kα pres),
    {1}, badSigma fun b => atLeast (allSubsets (Fin u → Fin n)) (lam b.1)⟩

end Blocks

end AdvFTQC.LargeAlphabet


