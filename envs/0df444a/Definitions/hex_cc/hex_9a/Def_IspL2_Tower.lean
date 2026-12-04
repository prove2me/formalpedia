-- Prove2me | Definitions.hex_cc.hex_9a.Def_IspL2_Tower
-- name    : IspL2_Tower
-- status  : Definition
-- author  : @LG
-- created : 2026-12-04T19:35:15.885636+00:00
-- url     : https://prove2.me/theorems/cc9a29a4-8479-5e74-b6e9-d873ad92305d
-- title:
--   The abstract tower record for the $\\ell^2$ invariant-subspace construction
-- statement:
--   The abstract tower record of the $\ell^2$ invariant-subspace counterexample (paper \S4).
--
--   The construction of the counterexample iterates the block-refinement step (Lemma 3.2) to produce an
--   increasing sequence of finite-dimensional complex inner-product spaces $K_0 \subset K_1 \subset K_2 \subset \cdots$
--   with operators $T_n : K_n \to K_n$ and isometric embeddings $V_n : K_n \hookrightarrow K_{n+1}$. A
--   **tower** packages exactly the data and hypotheses that the final limit step on $\ell^2$ consumes:
--
--   1. spaces $K_n$ (`K`) with operators $T_n$ (`T`) and embeddings `V : K n \hookrightarrow K (n+1)`;
--   2. the maps $V^-_{n+1}, V^+_{n+1} : K_{n+1} \to K_n$ (`Vm`, `Vp`);
--   3. constants $\tau_n, \mu_n > 0$ with $\tau_0 = \mu_0 = 1$, $\tau_{n+1} \le \tau_n/2$;
--   4. $\gamma_{n+1} := 24\,L(T_n)\,\tau_{n+1} \le 2^{-n-3}\,\mu_k$ for all $k \le n$;
--   5. $\|T_n\| + \tau_{n+1} \le 1$ (all $T_n$ are contractions);
--   6. from Lemma 3.2(a): $\|T_{n+1} V_n b - V_n T_n b\| \le \tau_{n+1}\|b\|$ and
--      $\|p(T_{n+1})\| \le \|p(T_n)\| + \ell(p)\,\tau_{n+1}$;
--   7. from Lemma 3.2(b) (Reach): for $\|v\|, \|w\| \le 2$ with $\|V^-_{n+1} v\| \ge \frac12$ and
--      $\|V^+_{n+1} w\| \ge \frac12$, some $A \in I_1(T_{n+1})$ has $\operatorname{Re}\langle w, A v\rangle \ge \mu_{n+1}$;
--   8. from Lemma 3.2(c) (Split): for $A_\pm \in I_1(T_n)$ there is $G \in I_1(T_{n+1})$ within
--      $24\,L(T_n)\,\tau_{n+1}$ (in bilinear form) of $A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+$;
--   9. $\dim K_n < \dim K_{n+1}$ (so the closed union of the $K_n$ in $\ell^2$ is infinite-dimensional).
--
--   The bundle is a verbatim port (namespace renamed) of the `structure Tower` of `Minimal/Tower.lean` of the
--   source repository, compiled against Mathlib revision `0df444a3`. The existence of such a tower is the
--   problem `IspL2.exists_tower`; the limit step turning a tower into an operator on $\ell^2$ with no
--   non-trivial closed invariant subspace is the problem `IspL2.tower_no_invariant_subspace`.
-- source:
--   Claude (Anthropic), A counterexample to the invariant subspace problem on l2, 2026, Minimal/Tower.lean (structure Tower), https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import Definitions.hex_0c.hex_f9.Def_IspL2_Blocks

/-!
# The tower (what the Construction delivers)

An abstract record `Tower` of what the paper's Construction (§4) produces:
spaces `K_n` with operators `T_n`, the embeddings `K_n ⊂ K_{n+1}`, the maps `V⁻_{n+1}, V⁺_{n+1}`,
the constants `τ_n, μ_n, L_n = L(T_n), γ_{n+1} = 24 L_n τ_{n+1}`, and, as further fields of the
record (hypotheses, all proved for the actual construction in the source's `Minimal.Construction`):
the paper's Lemma 3.2 (a) in the form of the two consequences the proof uses
(`‖T_{n+1} b − T_n b‖ ≤ τ_{n+1}‖b‖` for `b ∈ K_n` and `‖p(T_{n+1})‖ ≤ ‖p(T_n)‖ + (Σ i|c_i|) τ_{n+1}`),
(b) Reach, (c) Split in bilinear form, the identity `V±_m b = b` and inequality (3), the paper's
bookkeeping `τ_0 = μ_0 = 1`, `τ_{n+1} ≤ τ_n/2`, `γ_{n+1} ≤ 2^{−n−3} μ_k` for every `k ≤ n`,
`‖T_n‖ + τ_{n+1} ≤ 1`, and `dim K_n < dim K_{n+1}`.  A construction of such a record from
Lemma 3.2 is the problem `IspL2.exists_tower`; the final limit step on ℓ² is the problem
`IspL2.tower_no_invariant_subspace`.

Indexing: `V n` embeds `K n` in `K (n+1)`; `Vm n`, `Vp n` are `V⁻_{n+1}, V⁺_{n+1} : K_{n+1} → K_n`;
`τ n`, `μ n` are `τ_n, μ_n`; the paper's `γ_{n+1} = 24 L_n τ_{n+1}` is
`24 * Lconst (T n) * τ (n + 1)`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspL2

structure Tower where
  /-- the spaces `K_n` -/
  K : ℕ → Type
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  /-- the operators `T_n` -/
  T : ∀ n, K n →L[ℂ] K n
  /-- the isometric embedding `K_n ⊂ K_{n+1}`, `b ↦ ([b]_0 + [b]_{D−1})/√2` -/
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- `V⁻_{n+1} : K_{n+1} → K_n` -/
  Vm : ∀ n, K (n + 1) →L[ℂ] K n
  /-- `V⁺_{n+1} : K_{n+1} → K_n` -/
  Vp : ∀ n, K (n + 1) →L[ℂ] K n
  τ : ℕ → ℝ
  μ : ℕ → ℝ
  τ_pos : ∀ n, 0 < τ n
  μ_pos : ∀ n, 0 < μ n
  /-- Paper: `τ_0 = 1` -/
  τ_zero : τ 0 = 1
  /-- Paper: `µ_0 = 1` -/
  μ_zero : μ 0 = 1
  /-- Paper: "choose … 0 < τ_{n+1} ≤ τ_n/2" -/
  τ_half : ∀ n, τ (n + 1) ≤ τ n / 2
  /-- Paper: "γ_{n+1} := 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0, …, µ_n)" -/
  γ_le : ∀ n k, k ≤ n → 24 * Lconst (T n) * τ (n + 1) ≤ (1 / 2) ^ (n + 3) * μ k
  /-- Paper, §4: "‖T_n‖ + τ_{n+1} ≤ Σ_{1≤m≤n+1} τ_m < 1" -/
  norm_T : ∀ n, ‖T n‖ + τ (n + 1) ≤ 1
  /-- from Lemma 3.2(a), `‖S − t ⊗ 1‖ ≤ τ` applied to the embedded `b`: `‖T_{n+1} b − T_n b‖ ≤ τ_{n+1} ‖b‖`, `b ∈ K_n` -/
  inter : ∀ n (v : K n), ‖T (n + 1) (V n v) - V n (T n v)‖ ≤ τ (n + 1) * ‖v‖
  /-- from Lemma 3.2(a) and (1): `‖p(T_{n+1})‖ ≤ ‖p(T_n ⊗ 1)‖ + (Σ i|c_i|)‖T_{n+1} − T_n ⊗ 1‖` -/
  aeval_le : ∀ n (p : ℂ[X]), ‖aeval (T (n + 1)) p‖ ≤ ‖aeval (T n) p‖ + ell p * τ (n + 1)
  /-- Paper (3): `V⁻_m b = b` for `b ∈ K_{m−1}` -/
  Vm_V : ∀ n (b : K n), Vm n (V n b) = b
  /-- Paper (3): `V⁺_m b = b` for `b ∈ K_{m−1}` -/
  Vp_V : ∀ n (b : K n), Vp n (V n b) = b
  /-- Paper (3): `½ Σ± ‖V±_m v‖² ≤ ‖v‖²` -/
  pyth : ∀ n (v : K (n + 1)), (‖Vm n v‖ ^ 2 + ‖Vp n v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  /-- Paper, Lemma 3.2(b) Reach, for the block `(K_{n+1}, T_{n+1})` with constant `µ_{n+1}` -/
  reach : ∀ n (v w : K (n + 1)), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm n v‖ → 1 / 2 ≤ ‖Vp n w‖ →
    ∃ A ∈ I1 (T (n + 1)), μ (n + 1) ≤ (⟪w, A v⟫_ℂ).re
  /-- Paper, Lemma 3.2(c) Split, from `(K_n, T_n)` to `(K_{n+1}, T_{n+1})` with constant `24 L_n τ_{n+1}`,
  the operator `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊ = ½((V⁺)*A₊V⁺ + (V⁻)*A₋V⁻)` being described by its bilinear form
  (`Tower.split_op` restates this with the operator norm) -/
  split : ∀ n (Ap Am : K n →L[ℂ] K n), Ap ∈ I1 (T n) → Am ∈ I1 (T n) →
    ∃ G ∈ I1 (T (n + 1)), ∀ v w : K (n + 1),
      ‖⟪w, G v⟫_ℂ - (⟪Vp n w, Ap (Vp n v)⟫_ℂ + ⟪Vm n w, Am (Vm n v)⟫_ℂ) / 2‖
        ≤ 24 * Lconst (T n) * τ (n + 1) * ‖v‖ * ‖w‖
  /-- `dim K_n < dim K_{n+1}` (so the closure of `⋃ K_n`, which is `ℓ²` in `Minimal.Limit`, is infinite-dimensional) -/
  rank_lt : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))

attribute [instance] Tower.nacg Tower.ips Tower.fd

end IspL2


