-- Prove2me | Definitions.hex_27.hex_06.Def_MinModulusBinaryLayerData
-- name    : MinModulusBinaryLayerData
-- status  : Definition
-- author  : @jarfo
-- created : 2026-10-21T13:15:56.892118+00:00
-- url     : https://prove2.me/theorems/27066f8c-87f9-4a11-8774-68a613d73e9f
-- title:
--   Binary sum layers and distinct-half-sum source fibers
-- statement:
--   For a tuple $g$ in an abelian group, let $C_d$ be the finite set of sums of exactly $d$ entries with repetition. Define $L_{m,j}=C_m+2\cdot C_j$, of total degree $m+2j$.
--
--   For the layer difference $V=L_{m+2,j}\setminus L_{m,j+1}$, sources are pairs $(y,S)$ with $y\in C_j$ a group value and $S$ a coordinate subset of size $m+2$. Their value is $2y+\sum_{i\in S}g_i$. Sources landing in $L_{m,j+1}$ and those outside it are stored separately. For each $x\in V$, the fiber contains the outside sources of value $x$; the collision count is the sum of $\binom{|\mathrm{fiber}(x)|}{2}$ over $x\in V$.
--
--   These definitions count each halved value once, even when it has several multiset representations, and allow every halved degree $j$. They assert no counting inequality or min-modulus bound.

import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

set_option autoImplicit false
set_option maxHeartbeats 0
open Finset
open scoped Classical Pointwise
namespace BinaryLayerExport
variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
noncomputable def cover (g : ι → G) (A : Finset ι) (d : ℕ) : Finset G :=
  (univ : Finset (Sym A d)).image (fun s => (s.val.map (fun i => g i.val)).sum)

noncomputable def repeated (g : ι → G) (A : Finset ι) (d : ℕ) : Finset G :=
  cover g A d + A.image (fun i => 2 • g i)

variable {n : ℕ}

noncomputable def squarefree (g : Fin n → G) (d : ℕ) : Finset G :=
  (univ.powersetCard d).image (fun S => ∑ i ∈ S, g i)

noncomputable def twice (X : Finset G) : Finset G := X.image (fun x => 2 • x)

noncomputable def layer (g : Fin n → G) (m j : ℕ) : Finset G :=
  cover g univ m + twice (cover g univ j)

noncomputable def sources (g : Fin n → G) (m j : ℕ) :
    Finset (G × Finset (Fin n)) :=
  cover g univ j ×ˢ univ.powersetCard (m+2)

def value (g : Fin n → G) (r : G × Finset (Fin n)) : G :=
  2 • r.1 + ∑ i ∈ r.2, g i

noncomputable def top (g : Fin n → G) (m j : ℕ) : Finset G :=
  layer g (m+2) j \ layer g m (j+1)

noncomputable def live (g : Fin n → G) (m j : ℕ) :
    Finset (G × Finset (Fin n)) :=
  (sources g m j).filter (fun r => value g r ∉ layer g m (j+1))

noncomputable def landed (g : Fin n → G) (m j : ℕ) :
    Finset (G × Finset (Fin n)) :=
  (sources g m j).filter (fun r => value g r ∈ layer g m (j+1))

noncomputable def fiber (g : Fin n → G) (m j : ℕ) (x : G) :
    Finset (G × Finset (Fin n)) := (live g m j).filter (fun r => value g r=x)

noncomputable def collisions (g : Fin n → G) (m j : ℕ) : ℕ :=
  ∑ x ∈ top g m j, (fiber g m j x).card.choose 2

end BinaryLayerExport


