-- Prove2me | Definitions.hex_60.hex_b4.Def_Werner2Copy_K
-- name    : Werner2Copy_K
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:48.899591+00:00
-- url     : https://prove2.me/theorems/60b460fa-ce8f-55ff-8db7-f1fcec465a6d
-- title:
--   The space $\mathcal K=M_d(\mathbb C)\oplus M_d(\mathbb C)$, $S_V$, $P_V$, $P_{V^\perp}$ and $h_V,g_V,K_V$ (Eq. (8))
-- statement:
--   Let $\mathcal K=M_d(\mathbb C)\oplus M_d(\mathbb C)$ with $\langle V,W\rangle_{\mathcal K}=\sum_{i=1}^2\mathrm{Tr}(V_i^*W_i)$ and $\|W\|_{\mathcal K}^2=\sum_i\|W_i\|_2^2$. A pair is **Hilbert–Schmidt orthonormal** if $\mathrm{Tr}(V_i^*V_j)=\delta_{ij}$. For $V\in\mathcal K$,
--
--   $$
--   S_VW=\Big(\sum_iV_i^*W_i,\ \sum_iW_iV_i^*\Big),\qquad S_V^*Z=(V_iZ_1+Z_2V_i)_{i=1,2},
--   $$
--
--   the latter being the adjoint of $S_V$ for $\langle\cdot,\cdot\rangle_{\mathcal K}$. Further $P_V=\tfrac12|V\rangle\langle V|$, $P_{V^\perp}=I_{\mathcal K}-P_V$, $V^\perp=\{W:\langle V,W\rangle_{\mathcal K}=0\}$, and
--
--   $$
--   h_V=\tfrac12\langle V,S_V^*S_VV\rangle,\qquad g_V=\tfrac1{\sqrt2}P_{V^\perp}S_V^*S_VV,\qquad K_V=P_{V^\perp}S_V^*S_VP_{V^\perp}|_{V^\perp}.
--   $$
--
--   For an orthonormal pair, $P_V$ and $P_{V^\perp}$ are the orthogonal projections onto $\mathbb CV$ and $V^\perp$.
--
--   **Formalization Note** Pairs are `Fin 2 → Matrix (Fin d) (Fin d) ℂ` (the paper's indices $1,2$ are $0,1$). $h_V$ is recorded as the real part of the paper's complex number, which is real ($=\tfrac12\|S_VV\|_{\mathcal K}^2$). $K_V$ is written on all of $\mathcal K$ and evaluated only on $W\in V^\perp$ in the statements.
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Section 3.1, pp. 7-8

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-!
# The space `K = M_d(C) ⊕ M_d(C)`, the operator `S_V`, the projections `P_V`, `P_{V⊥}` and the
# quantities `h_V`, `g_V`, `K_V` of Eq. (8)

arXiv:2607.21367v3, Section 3.1, pp. 7-8. A pair `V = (V1, V2)` is a function `Fin 2 → M_d(C)`
(the paper's indices `1, 2` are `0, 1`). `⟨V, W⟩_K = Σ_i Tr(V_i* W_i)` (conjugate-linear in `V`).
`S_V W = (Σ_i V_i* W_i, Σ_i W_i V_i*)`, linear in `W`, conjugate-linear in `V`. Its adjoint with
respect to `⟨·,·⟩_K` is `S_V* Z = (V_i Z_1 + Z_2 V_i)_i`, since
`⟨S_V W, Z⟩_K = Σ_i Tr(W_i* (V_i Z_1 + Z_2 V_i))`. For a Hilbert–Schmidt orthonormal pair
(`Tr(V_i* V_j) = δ_ij`, so `‖V‖_K² = 2`): `P_V = ½|V⟩⟨V|`, `P_{V⊥} = I_K − P_V`,
`V⊥ = {W : ⟨V, W⟩_K = 0}`,
`h_V = ½⟨V, S_V* S_V V⟩_K`, `g_V = (1/√2) P_{V⊥} S_V* S_V V`, `K_V = P_{V⊥} S_V* S_V P_{V⊥}|_{V⊥}`.
`h_V` is recorded as the real part of the paper's complex number, which is real
(`= ½‖S_V V‖_K²`). The formulas below are written for every `V`; the paper uses them for
orthonormal pairs.
-/

/-- `K = M_d(C) ⊕ M_d(C)`, pairs `V = (V 0, V 1)` (the paper's `(V1, V2)`). -/
abbrev KSp (d : ℕ) := Fin 2 → Matrix (Fin d) (Fin d) ℂ

/-- `⟨V, W⟩_K = Σ_i Tr(V_i* W_i)`. -/
def innerK {d : ℕ} (V W : KSp d) : ℂ := ∑ i, trace ((V i)ᴴ * W i)

/-- `‖W‖_K² = Σ_i ‖W_i‖₂²`, with `‖X‖₂² = Σ_{a,b} |X_ab|²` (`WernerTwoCopy.frobSq`). -/
noncomputable def normSqK {d : ℕ} (W : KSp d) : ℝ := ∑ i, WernerTwoCopy.frobSq (W i)

/-- `V1, V2` are Hilbert–Schmidt orthonormal: `Tr(V_i* V_j) = δ_ij`. -/
def IsHSOrthonormal {d : ℕ} (V : KSp d) : Prop :=
  ∀ i j, trace ((V i)ᴴ * V j) = if i = j then 1 else 0

/-- `S_V W = (Σ_i V_i* W_i, Σ_i W_i V_i*)`. -/
def SOp {d : ℕ} (V W : KSp d) : KSp d := ![∑ i, (V i)ᴴ * W i, ∑ i, W i * (V i)ᴴ]

/-- The adjoint `S_V* Z = (V_i Z_1 + Z_2 V_i)_i` of `S_V` with respect to `⟨·,·⟩_K`
(here `Z_1 = Z 0`, `Z_2 = Z 1`). -/
def SOpAdj {d : ℕ} (V Z : KSp d) : KSp d := fun i => V i * Z 0 + Z 1 * V i

/-- `P_V W = ½ ⟨V, W⟩_K V`, i.e. `P_V = ½|V⟩⟨V|`. -/
noncomputable def projV {d : ℕ} (V W : KSp d) : KSp d := ((1 / 2 : ℂ) * innerK V W) • V

/-- `P_{V⊥} W = W − P_V W`. -/
noncomputable def projPerp {d : ℕ} (V W : KSp d) : KSp d := W - projV V W

/-- `h_V = ½⟨V, S_V* S_V V⟩_K` (Eq. (8)), as a real number (its real part; the value is real). -/
noncomputable def hV {d : ℕ} (V : KSp d) : ℝ := (1 / 2) * (innerK V (SOpAdj V (SOp V V))).re

/-- `g_V = (1/√2) P_{V⊥} S_V* S_V V` (Eq. (8)). -/
noncomputable def gV {d : ℕ} (V : KSp d) : KSp d :=
  ((Real.sqrt 2 : ℂ))⁻¹ • projPerp V (SOpAdj V (SOp V V))

/-- `K_V = P_{V⊥} S_V* S_V P_{V⊥}` (Eq. (8)); the paper restricts it to `V⊥`, and every statement
evaluates it only on `W ∈ V⊥`. -/
noncomputable def KV {d : ℕ} (V : KSp d) (W : KSp d) : KSp d :=
  projPerp V (SOpAdj V (SOp V (projPerp V W)))

end Werner2Copy


