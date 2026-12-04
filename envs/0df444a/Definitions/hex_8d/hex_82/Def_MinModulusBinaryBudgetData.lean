-- Prove2me | Definitions.hex_8d.hex_82.Def_MinModulusBinaryBudgetData
-- name    : MinModulusBinaryBudgetData
-- status  : Definition
-- author  : @jarfo
-- created : 2026-10-21T19:27:54.437894+00:00
-- url     : https://prove2.me/theorems/8d8255e5-907a-4404-8825-81b91e08bfaa
-- title:
--   Full binary moment scores and complementary halving certificates
-- statement:
--   For an $n$-tuple $g$ in an abelian group, let $C_d$ be its degree-$d$ multiset sumset and define
--   $$F_d=|C_d|-\sum_{i=0}^d\binom ni+1,\qquad L_{d,j}=C_{d-2j}+2\cdot C_j.$$
--   For $0\le j<\lfloor d/2\rfloor$, use the existing distinct-half-sum source data. Write $P_{d,j}$ for the collision-pair count on $L_{d,j}\setminus L_{d,j+1}$, and $Z_{d,j}$ for the count of sources landing in $L_{d,j+1}$. For a positive integer parameter $t$, define the rational layer score
--   $$b_{d,j}(t)=\frac{t|C_j|\binom n{d-2j}-P_{d,j}-tZ_{d,j}}{\binom{t+1}{2}}.$$
--   All subtraction in this formula is signed rational subtraction. Given a parameter function $t_{d,j}$, put $c(d)=\lceil d/2\rceil$ and
--   $$S_d=|L_{d,\lfloor d/2\rfloor}|+\sum_{j=0}^{\lfloor d/2\rfloor-1}b_{d,j}(t_{d,j})-|C_{c(d)}|-\sum_{i=c(d)+1}^{d}\binom ni.$$
--   The recursive certificate is
--   $$B_d=\begin{cases}F_d&d\le4,\\B_{c(d)}+S_d&d>4.\end{cases}$$
--   The bottom layer is its actual cardinality, so no injective-doubling assumption is hidden. Adding two certificates retains the multiplicity of common halving degrees. These definitions assert neither $B_d\le F_d$ nor a lower bound on $B_h+B_{n-h}$; those are separate proof obligations.

import Definitions.hex_27.hex_06.Def_MinModulusBinaryLayerData
import Mathlib.Algebra.Order.Field.Rat
import Lean.Elab.Tactic.Omega

/-! Rational lower certificates for complete binary-layer halving chains.
These are definitions, not assertions that the certificates are nonnegative. -/
set_option autoImplicit false
open Finset
open scoped Classical
namespace BinaryBudgetData
variable {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]

def ball (n d : ℕ) : ℚ := ∑ i ∈ range (d+1), (n.choose i : ℚ)

noncomputable def surplus (g : Fin n → G) (d : ℕ) : ℚ :=
  (BinaryLayerExport.cover g univ d).card - ball n d + 1

noncomputable def slice (g : Fin n → G) (d j : ℕ) : Finset G :=
  BinaryLayerExport.layer g (d-2*j) j

/-- Used only for j < d/2. All subtraction in the numerator is rational. -/
noncomputable def score (g : Fin n → G) (d j t : ℕ) : ℚ :=
  ((t : ℚ) * ((BinaryLayerExport.cover g univ j).card * n.choose (d-2*j)) -
    BinaryLayerExport.collisions g (d-2*j-2) j -
    (t : ℚ) * (BinaryLayerExport.landed g (d-2*j-2) j).card) /
      ((t+1).choose 2 : ℚ)

/-- Every layer, including j=0, is counted. The bottom is its actual cardinality,
so even-modulus losses from noninjective doubling are retained automatically. -/
noncomputable def step (g : Fin n → G) (t : ℕ → ℕ → ℕ) (d : ℕ) : ℚ :=
  (slice g d (d/2)).card + (∑ j ∈ range (d/2), score g d j (t d j)) -
    (BinaryLayerExport.cover g univ ((d+1)/2)).card - ball n d + ball n ((d+1)/2)

/-- Shared degrees in two separate calls are deliberately counted twice. -/
noncomputable def certificate (g : Fin n → G) (t : ℕ → ℕ → ℕ) (d : ℕ) : ℚ :=
  if d ≤ 4 then surplus g d
  else certificate g t ((d+1)/2) + step g t d
termination_by d
decreasing_by omega

end BinaryBudgetData


