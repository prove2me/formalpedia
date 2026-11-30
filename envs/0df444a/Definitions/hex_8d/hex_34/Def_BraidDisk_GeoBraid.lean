-- Prove2me | Definitions.hex_8d.hex_34.Def_BraidDisk_GeoBraid
-- name    : BraidDisk_GeoBraid
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T01:59:18.066497+00:00
-- url     : https://prove2.me/theorems/8d34d8f9-831b-4ad6-83db-5941f554213d
-- title:
--   Geometric $n$-braids in the unit cube
-- statement:
--   A **geometric $n$-braid** in the unit cube (the source's Definições 2.1.1–2.1.3) is an $n$-tuple of continuous strands $d_j : [0,1] \to [0,1]^2$, parametrized by the height $z \in [0,1]$ and recorded by (depth, projection) coordinates, such that:
--
--   - at height $0$ strand $j$ starts at the anchor $A_j = \big(\tfrac12, \tfrac{j+1}{n+1}\big)$, the $n$ anchor points spread evenly along a vertical segment of the top face;
--   - at height $1$ the strands end at the anchors permuted by a permutation $\pi \in S_n$;
--   - every depth coordinate stays inside $[0,1]$;
--   - at every height, distinct strands occupy distinct points (no collision at a level).
--
--   Formalized as the structure `GeoBraid n`, which bundles the strand map `Fin n → I → ℝ × ℝ` with the final permutation and the four conditions above. The anchor map `anchor n j = (1/2, (j+1)/(n+1))` and the faithful-projection encoding (depth coordinate $x$, projection coordinate $y$, height $z$) are fixed here, so the whole mission shares one concrete geometric model.
-- source:
--   Gisele Lima de Amorim, O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes, TCC (Bacharelado em Matemática), Universidade Federal de Alagoas, 2023, https://perma.cc/GLU4-9VF2, section 2.1, Definições 2.1.1–2.1.3, pp. 33–35

import Mathlib

/-!
# Geometric braids in the unit cube

This file formalizes the geometric $n$-braids of the source
(Amorim, *O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes*,
UFAL 2023, Definições 2.1.1 and 2.1.2, pp. 19-20).

The unit cube is $\mathbb{D} = [0,1]^3$.  The anchor points are
$A_i = (1/2, (i+1)/(n+1), 1)$ and $B_i = (1/2, (i+1)/(n+1), 0)$ for the $0$-based
index $i : \mathrm{Fin}\ n$ (the source uses the 1-based convention
$A_i = (1/2, i/(n+1), 1)$; its $A_2 = (1/2, 2/(n+2), 1)$ is a typo for $2/(n+1)$).

Condition (3) of Definição 2.1.2 (each level plane $z = s$ meets each strand in exactly
one point) is realized by parametrizing each strand by its height: a strand is a
continuous function $[0,1] \to [0,1]^2$, $z \mapsto (x, y)$, giving the point of the
strand in the level plane $z = s$; the height is the parameter itself.  The first
coordinate $x$ records the depth (over/under at crossings) and the second coordinate
$y$ the position in the faithful projection.
-/

namespace BraidDisk

open scoped unitInterval
open Set

/-- The point $A_i$ (equivalently $B_i$) in the faithful projection: the pair
$(1/2, (i+1)/(n+1))$ of the $0$-based strand index $i$. -/
noncomputable def anchor (n : ℕ) (i : Fin n) : ℝ × ℝ :=
  (1 / 2, ((i : ℕ) + 1) / (n + 1))

/-- A geometric $n$-braid (Definição 2.1.2): `n` strands in the unit cube, parametrized
by height, with data.  The braid conditions (`BraidCond`) are bundled in `GeoBraid`. -/
structure BraidData (n : ℕ) where
  /-- The $(x, y)$-point of strand $i$ in the level plane $z = t$. -/
  strand : Fin n → I → ℝ × ℝ
  /-- The permutation of the strands induced by the braid (Observação 2.1.3):
  strand $i$ runs from $A_i$ down to $B_{\pi(i)}$. -/
  π : Equiv.Perm (Fin n)

/-- The braid conditions of Definição 2.1.2 for a `BraidData`:

1. each strand starts at $A_i$ (top face) and ends at $B_{\pi(i)}$ (bottom face);
2. each strand is continuous and stays inside the unit square $[0,1]^2$ in each
   level plane;
3. distinct strands meet no level plane in the same point (mutual disjointness). -/
def BraidCond (n : ℕ) (b : BraidData n) : Prop :=
  (∀ i : Fin n, b.strand i 0 = anchor n i) ∧
  (∀ i : Fin n, b.strand i 1 = anchor n (b.π i)) ∧
  (∀ i : Fin n, Continuous (b.strand i)) ∧
  (∀ i : Fin n, ∀ z : I, (b.strand i z).1 ∈ Icc 0 1) ∧
  (∀ (t : I) (i j : Fin n), i ≠ j → b.strand i t ≠ b.strand j t)

/-- A geometric $n$-braid: braid data satisfying the braid conditions. -/
structure GeoBraid (n : ℕ) where
  toBraidData : BraidData n
  cond : BraidCond n (toBraidData)

end BraidDisk


