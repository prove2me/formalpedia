-- Prove2me | Definitions.hex_45.hex_71.Def_TrotterError_NestedIntegral
-- name    : TrotterError_NestedIntegral
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:39.176013+00:00
-- url     : https://prove2.me/theorems/4571b253-5c26-575f-9aa6-c5832d1de279
-- title:
--   The iterated integral of a monomial in Lemma B.2 (178), with upper limits among earlier variables
-- statement:
--   For exponents $p_1,\dots,p_\Gamma$ and a choice of upper limits $\tau_{<\gamma}\in\{\tau,\tau_1,\dots,\tau_{\gamma-1}\}$ (`lim j ≤ j`, $0$ meaning $\tau$), `nestedInt` is
--   $$\int_0^\tau d\tau_1\cdots\int_0^{\tau_{<\gamma}}d\tau_\gamma\cdots\int_0^{\tau_{<\Gamma}}d\tau_\Gamma\;\tau_1^{p_1}\cdots\tau_\Gamma^{p_\Gamma},$$
--   with oriented interval integrals, built from the outermost integral inwards.
--
--   **Formalization Note** The variables are stored in a vector indexed by $0,\dots,\Gamma$ (index $0$ is $\tau$); each integral overwrites its own entry, so the limit of $\tau_{\gamma}$ reads only $\tau$ or an earlier variable.
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Lemma B.2 (178), p. 49

import Definitions.hex_a9.hex_6f.Def_TrotterError_Basic

namespace TrotterError

noncomputable section

/-- The iterated integral of Lemma B.2 (178), p. 49, built from the innermost level outwards:
`nestedIntAux Γ lim p k v` performs the last `k` integrations. The variable `τ_{j+1}` (`j : Fin Γ`,
`0`-based) is stored in `v (j + 1)` and `v 0 = τ`; the upper limit of the integral over `τ_{j+1}`
is `v (lim j)`, where `lim j ≤ j` selects `τ_<γ ∈ {τ, τ_1, …, τ_{γ−1}}` (`0` means `τ`). With all
`Γ` integrations done the integrand is the monomial `τ_1^{p_1} ⋯ τ_Γ^{p_Γ}`. -/
def nestedIntAux (Γ : ℕ) (lim : (j : Fin Γ) → Fin (j.val + 1)) (p : Fin Γ → ℕ) :
    ℕ → (Fin (Γ + 1) → ℝ) → ℝ
  | 0, v => ∏ j : Fin Γ, v j.succ ^ p j
  | k + 1, v =>
      if h : Γ - (k + 1) < Γ then
        ∫ s in (0 : ℝ)..(v ⟨(lim ⟨Γ - (k + 1), h⟩).val, by omega⟩),
          nestedIntAux Γ lim p k (Function.update v (⟨Γ - (k + 1), h⟩ : Fin Γ).succ s)
      else 0

/-- `∫_0^τ dτ_1 ⋯ ∫_0^{τ_<γ} dτ_γ ⋯ ∫_0^{τ_<Γ} dτ_Γ τ_1^{p_1} ⋯ τ_Γ^{p_Γ}` (178), oriented integrals. -/
def nestedInt (Γ : ℕ) (lim : (j : Fin Γ) → Fin (j.val + 1)) (p : Fin Γ → ℕ) (τ : ℝ) : ℝ :=
  nestedIntAux Γ lim p Γ (fun _ => τ)

end

end TrotterError


