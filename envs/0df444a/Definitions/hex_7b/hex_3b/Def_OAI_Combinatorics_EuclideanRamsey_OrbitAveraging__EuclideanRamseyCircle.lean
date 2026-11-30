-- Prove2me | Definitions.hex_7b.hex_3b.Def_OAI_Combinatorics_EuclideanRamsey_OrbitAveraging__EuclideanRamseyCircle
-- name    : OAI_Combinatorics_EuclideanRamsey_OrbitAveraging__EuclideanRamseyCircle
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T12:20:28.541524+00:00
-- url     : https://prove2.me/theorems/7b3bda0b-38d1-46bd-86f9-22fcaffa4694
-- title:
--   Orbit words, orbit-wise closeness and cost bounds, and averaging evolutions of group-valued functions
-- statement:
--   Let $G$ and $H$ be groups and let $H$ act on a set $X$, written $(h,x)\mapsto hx$; the orbit of $x\in X$ is $\{hx:\ h\in H\}$. Functions $w:X\to G$ are multiplied pointwise.
--
--   1. **Orbit words.** For a letter map $\ell:X\to G$, the relation $\mathrm{OW}_\ell(w,m)$, for $w:X\to G$ and $m\in\mathbb{N}$, is the smallest one such that every constant function $x\mapsto g$ ($g\in G$) has degree $0$; for each $h\in H$ the translated letter map $x\mapsto\ell(hx)$ has degree $1$; and $\mathrm{OW}_\ell(u,m)$ together with $\mathrm{OW}_\ell(v,n)$ implies $\mathrm{OW}_\ell(uv,m+n)$.
--   2. **Closeness on an orbit.** For a subgroup $N\le G$ and $x\in X$, the function $w$ is *$N$-close on the orbit of $x$* if $w(y)\,w(z)^{-1}\in N$ for all $y,z$ in the orbit of $x$.
--   3. **Orbit bound.** Let $L\le G$ be a subgroup and $\gamma$ a normal cost on $L$, that is, a function $\gamma:G\to\mathbb{R}$ with $\gamma\ge 0$ and $\gamma(1)=0$ which on $L$ satisfies $\gamma(g^{-1})=\gamma(g)$, $\gamma(kgk^{-1})=\gamma(g)$ for all $k\in G$, and $\gamma(gh)\le\gamma(g)+\gamma(h)$. For $B\in\mathbb{R}$, the function $w$ is *$B$-bounded on the orbit of $x$* if it is $L$-close there and
--   $$\gamma\bigl(w(y)\,w(z)^{-1}\bigr)\le B\qquad\text{for all } y,z \text{ in the orbit of } x.$$
--   4. **Evolution.** Let $H$ be finite, enumerated in a fixed order as $h_1,\dots,h_{|H|}$, and let $\bar v(x)=v(h_1x)\,v(h_2x)\cdots v(h_{|H|}x)$ be the orbit average of $v:X\to G$. The relation $\mathrm{Ev}(w,m;\,v,n)$, between pairs $(w,m)$ and $(v,n)$ of functions $X\to G$ and natural numbers, is the smallest one such that $\mathrm{Ev}(w,m;\,w,m)$ holds; $\mathrm{Ev}(w,m;\,v,n)$ implies $\mathrm{Ev}(w,m;\,x\mapsto v(x)a,\ n)$ for every $a\in G$ (right normalization); and $\mathrm{Ev}(w,m;\,v,n)$ implies $\mathrm{Ev}(w,m;\,\bar v,\ |H|\,n)$ (averaging). Thus $(v,n)$ arises from $(w,m)$ by finitely many normalization and averaging steps, the counter being multiplied by $|H|$ at each averaging.
--
--   Both moves of an evolution turn an orbit word of degree $m$ into an orbit word whose degree is the new counter, and they preserve closeness on orbits with respect to a normal subgroup. Normalizing by $w(x)^{-1}$ and then averaging upgrades $N$-closeness on the orbit of $x$, for normal $N$, to $[N,N]$-closeness. Moreover, if all values of $v$ on the orbit of $x$ lie in a normal subgroup $L$ and have cost at most $B$, then averaging followed by right normalization with $v(x)^{-1}$ gives values in $L$ of cost at most $(|H|-1)B$, while the counter is multiplied by $|H|$, so costs shrink relative to the counter. Iterating along the derived series, a finite group acting on a finite set yields orbit words that are close on every orbit with cost small compared with their degree; these are the raw material for correction paths in the construction of monochromatic congruent copies.
--
--   **Formalization Note** `OrbitWords`, `OrbitIn` (closeness), `OrbitBound` (taking `c : NormalCost L`) and `Evolution` (constructors `refl`, `normalize`, `average`, the last using `orbitAverage` and `Fintype.card H * n`) are the four definitions; `[Fintype H]` is assumed only for `Evolution`, and the acting group is an implicit argument of all four. The orbit average uses the enumeration `Finset.univ.toList` of `H`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/EuclideanRamsey/OrbitAveraging.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/EuclideanRamsey/OrbitAveraging.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the EuclideanRamseyCircle mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_f4.hex_4f.Def_EuclideanRamseyCircle
import Definitions.hex_e0.hex_04.Def_OAI_Combinatorics_EuclideanRamsey_Model__EuclideanRamseyCircle
import Definitions.hex_e7.hex_c5.Def_OAI_Combinatorics_EuclideanRamsey_CircleInterpolation
import Definitions.hex_9f.hex_5e.Def_OAI_Combinatorics_EuclideanRamsey_CircleRows
import Definitions.hex_42.hex_50.Def_OAI_Combinatorics_EuclideanRamsey_CircleExtension
import Definitions.hex_d6.hex_ff.Def_OAI_Combinatorics_EuclideanRamsey_TensorNecessity__EuclideanRamseyCircle
import Definitions.hex_ca.hex_c8.Def_OAI_Combinatorics_EuclideanRamsey_TensorDescent__EuclideanRamseyCircle
import Definitions.hex_78.hex_31.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingKernel__EuclideanRamseyCircle
import Definitions.hex_fb.hex_2f.Def_OAI_Combinatorics_EuclideanRamsey_Hessian__EuclideanRamseyCircle
import Definitions.hex_f6.hex_d3.Def_OAI_Combinatorics_EuclideanRamsey_DifferentialSplitting__EuclideanRamseyCircle
import Definitions.hex_aa.hex_da.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingMatrix__EuclideanRamseyCircle
import Definitions.hex_79.hex_48.Def_OAI_Combinatorics_EuclideanRamsey_LatticeMoments__EuclideanRamseyCircle
import Definitions.hex_59.hex_b2.Def_OAI_Combinatorics_EuclideanRamsey_Discretization__EuclideanRamseyCircle
import Definitions.hex_fd.hex_e5.Def_OAI_Combinatorics_EuclideanRamsey_AdicLifting__EuclideanRamseyCircle
import Definitions.hex_93.hex_59.Def_OAI_Combinatorics_EuclideanRamsey_TensorPresentation__EuclideanRamseyCircle
import Definitions.hex_e7.hex_14.Def_OAI_Combinatorics_EuclideanRamsey_SignedRows__EuclideanRamseyCircle
import Definitions.hex_9d.hex_a8.Def_OAI_Combinatorics_EuclideanRamsey_FiniteEuclidean__EuclideanRamseyCircle
import Definitions.hex_a9.hex_13.Def_OAI_Combinatorics_EuclideanRamsey_PathFractions__EuclideanRamseyCircle
import Definitions.hex_13.hex_05.Def_OAI_Combinatorics_EuclideanRamsey_DerivedFractions__EuclideanRamseyCircle
import Definitions.hex_d5.hex_68.Def_OAI_Combinatorics_EuclideanRamsey_PathWords__EuclideanRamseyCircle
import Definitions.hex_03.hex_15.Def_OAI_Combinatorics_EuclideanRamsey_UltrafilterStrings__EuclideanRamseyCircle
import Definitions.hex_ee.hex_3f.Def_OAI_Combinatorics_EuclideanRamsey_PathSynchronization__EuclideanRamseyCircle
import Definitions.hex_08.hex_6e.Def_OAI_Combinatorics_EuclideanRamsey_CornerGroup__EuclideanRamseyCircle
import Definitions.hex_b2.hex_00.Def_OAI_Combinatorics_EuclideanRamsey_ColoringCompactness__EuclideanRamseyCircle
import Definitions.hex_9b.hex_f4.Def_OAI_Combinatorics_EuclideanRamsey_NormalCost__EuclideanRamseyCircle

namespace OAI

universe uGroup uAction uPoint

noncomputable section

open scoped TensorProduct RealInnerProductSpace
open scoped BigOperators
open Real Filter Topology MeasureTheory Polynomial
open Matrix MeasureTheory
open MeasureTheory
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory Matrix
open scoped TensorProduct
open scoped BigOperators Pointwise Topology
open MeasureTheory Filter
open scoped BigOperators Pointwise
open scoped BigOperators Topology
open scoped TensorProduct BigOperators
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open scoped BigOperators RealInnerProductSpace
open Filter
open Set

namespace EuclideanRamsey
open scoped BigOperators
variable {G : Type uGroup} {H : Type uAction} {X : Type uPoint} [Group G] [Group H] [MulAction H X]

inductive OrbitWords (letter : X → G) : (X → G) → ℕ → Prop
  | diag (g : G) : OrbitWords letter (fun _ => g) 0
  | point (h : H) : OrbitWords letter (fun x => letter (h•x)) 1
  | mul {u v m n} : OrbitWords letter u m → OrbitWords letter v n → OrbitWords letter (u*v) (m+n)
namespace OrbitWords
variable {letter : X → G} {w : X → G} {m : ℕ}
end OrbitWords

def OrbitIn (N : Subgroup G) (w : X → G) (x : X) : Prop :=
  ∀ y z,SameOrbit (H:=H) x y → SameOrbit (H:=H) x z → w y*(w z)⁻¹∈N

def OrbitBound {L : Subgroup G} (c : NormalCost L) (w : X → G) (b : ℝ) (x : X) : Prop :=
  OrbitIn (H:=H) L w x ∧ ∀ y z,SameOrbit (H:=H) x y → SameOrbit (H:=H) x z →
    c.cost (w y*(w z)⁻¹)≤b

end EuclideanRamsey
namespace EuclideanRamsey
open scoped BigOperators
variable {G : Type uGroup} {H : Type uAction} {X : Type uPoint} [Group G] [Group H] [MulAction H X] [Fintype H]

inductive Evolution : (X → G) → ℕ → (X → G) → ℕ → Prop
  | refl (w m) : Evolution w m w m
  | normalize {w m v n} : Evolution w m v n → (a : G) →
      Evolution w m (fun x => v x*a) n
  | average {w m v n} : Evolution w m v n →
      Evolution w m (orbitAverage (H:=H) v) (Fintype.card H*n)
namespace Evolution
variable {w v u : X → G} {m n k : ℕ}
end Evolution

end EuclideanRamsey
namespace EuclideanRamsey
open scoped BigOperators
variable {G : Type uGroup} {H : Type uAction} {X : Type uPoint} [Group G] [Group H] [MulAction H X] [Fintype H] [Fintype X]

end EuclideanRamsey

end

end OAI


