-- Prove2me | Definitions.hex_92.hex_70.Def_SPGT_S58a
-- name    : SPGT_S58a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:02:42.394162+00:00
-- url     : https://prove2.me/theorems/9270e19f-3a40-5eab-a428-e06c64ebe4a2
-- title:
--   Weighted tracks and K4-subdivisions inside J
-- statement:
--   Auxiliary notions for working with an appearance $L(H)$ of a 3-connected graph $J$ at the level of $J$ itself (Chudnovsky–Robertson–Seymour–Thomas, *The strong perfect graph theorem*, §5, statement 5.3). Here $H$ is a bipartite subdivision of $J$ in which the edge $uv$ of $J$ becomes a branch of length $\ell(uv)$.
--
--   1. **Weighted track length.** For a list $x_0,\dots,x_k$ of vertices,
--   $$\mathrm{trackLen}_\ell(x_0\dots x_k)=\sum_{i<k}\ell(x_ix_{i+1}).$$
--   If the list is a path of $J$, this is the length of the corresponding path of $H$.
--
--   2. **$K_4$-subdivision in $J$.** This consists of four distinct branch vertices $\varphi(0),\dots,\varphi(3)$ and, for $u\ne v$, a path $T_{uv}$ of $J$ from $\varphi(u)$ to $\varphi(v)$, with $T_{vu}$ the reverse of $T_{uv}$. The interior of $T_{uv}$ avoids the branch vertices and every path of a different pair.
--
--   3. **Degenerate.** The subdivision is degenerate with respect to $\ell$ if some four of its paths form a cycle through all four branch vertices, $\varphi(a)\varphi(b)\varphi(c)\varphi(d)$, and each of these four paths has weighted length $1$. In $H$ this says that some 4-cycle contains all four branch vertices.
--
--   4. **Bipartite weight.** $\ell$ is a bipartite weight on $J$ if $\ell(uv)=\ell(vu)\ge 1$ for every edge $uv$, and there is a colouring $\mathrm{col}:V(J)\to\mathbb Z/2$ with $\mathrm{col}(u)+\mathrm{col}(v)\equiv\ell(uv)\pmod 2$ for every edge. Equivalently, the subdivision $H$ is bipartite.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), Section 5, pp. 74-75, statement 5.3 and the definition of degenerate appearances of K4 (p. 72)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph

namespace SPGT.S58a

/-- The weighted length `ℓ(x₀x₁) + ⋯ + ℓ(x_{k-1}x_k)` of a list `[x₀, …, x_k]` of vertices. -/
def trackLen {W : Type*} (ℓ : W → W → ℕ) (L : List W) : ℕ :=
  (List.zipWith ℓ L L.tail).sum

/-- `(φ, T)` is a subdivision of `K₄` inside `J`: four distinct branch vertices `φ 0, …, φ 3`, and
for `u ≠ v` a track `T u v` of `J` from `φ u` to `φ v` (`T v u` its reverse) whose interior
avoids the branch vertices and every track of a different pair. -/
def IsK4Sub {W : Type*} (J : SimpleGraph W) (φ : Fin 4 → W) (T : Fin 4 → Fin 4 → List W) : Prop :=
  Function.Injective φ ∧
    (∀ u v, u ≠ v → IsTrackIn J (T u v) ∧ (T u v).head? = some (φ u) ∧
      (T u v).getLast? = some (φ v) ∧ T v u = (T u v).reverse ∧
      ∀ z ∈ (T u v).tail.dropLast, z ∉ Set.range φ) ∧
    (∀ u v w x, u ≠ v → w ≠ x → s(u, v) ≠ s(w, x) → ∀ z ∈ (T u v).tail.dropLast, z ∉ T w x)

/-- The subdivision `T` is degenerate for the edge lengths `ℓ`: some four tracks forming a
cycle through all four branch vertices have weighted length one. -/
def IsDegenK4Sub {W : Type*} (ℓ : W → W → ℕ) (T : Fin 4 → Fin 4 → List W) : Prop :=
  ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    trackLen ℓ (T a b) = 1 ∧ trackLen ℓ (T b c) = 1 ∧ trackLen ℓ (T c d) = 1 ∧
    trackLen ℓ (T d a) = 1

/-- `ℓ` is a bipartite system of branch lengths on `J`: positive and symmetric on edges, with a
2-colouring `col` such that `col u + col v ≡ ℓ(uv) (mod 2)` for every edge. -/
def IsBipWeight {W : Type*} (J : SimpleGraph W) (ℓ : W → W → ℕ) : Prop :=
  (∀ u v, J.Adj u v → 1 ≤ ℓ u v ∧ ℓ v u = ℓ u v) ∧
    ∃ col : W → ZMod 2, ∀ u v, J.Adj u v → col u + col v = (ℓ u v : ZMod 2)

end SPGT.S58a


