-- Prove2me | Definitions.hex_91.hex_5f.Def_FourBlockIP350_NF_Spec
-- name    : FourBlockIP350_NF_Spec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:40:55.733777+00:00
-- url     : https://prove2.me/theorems/915fcda3-3fc4-5742-bf95-82b267460863
-- title:
--   Best-step oracle specification for generalized hmBcfold augmentation
-- statement:
--   Specification of a best-step oracle for the Graver-best augmentation solver of Theorem 2.8.
--
--   A function `bs` meets the specification if it does the following. Take any bounded generalized $n$-fold instance $Q$ with block entries of absolute value at most $\Delta$, any point $z$ of its box, any step length $\lambda>0$, any $\ell_1$ bound $G$, and any padding list of length at least $\mathrm{dpNeed}(K,\Delta,G)$. Then `bs` returns $(c^\top g, g)$ for a step $g$ that solves
--   $$\min\{c^\top g:\ \|g\|_1\le G,\ Eg=0,\ \ell\le z+\lambda g\le u\}.$$
--   Here $E$ is the constraint matrix of $Q$ and $[\ell,u]$ its box. The feasible set is finite and contains $g=0$.
--
--   The best-step oracle is the inner subroutine of each augmentation round. Theorem 2.8 implements it by a dynamic program over the bricks.
-- source:
--   Theorem 2.8 of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), p. 5; Graver-best augmentation of Eisenbrand–Hunkenschröder–Klein (arXiv:1802.06289)

import Mathlib
import Definitions.hex_36.hex_e7.Def_FourBlockIP350_NF_Alg
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
namespace FourBlockIP350.NF
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
def BSSpec (bs : BS) : Prop :=
  ∀ (K n Δ : ℕ) (Q : BoundedNFold K n), Q.blocks.Bounded Δ →
  ∀ z : LocalCol K n → ℤ, inBox Q z → ∀ lam : ℤ, 0 < lam →
  ∀ (G : ℕ) (pad : List Unit), dpNeed K Δ G ≤ pad.length →
    ∃ g : LocalCol K n → ℤ,
      bs (instData Q, vecOf z, lam, G, pad) = (∑ j, Q.c j * g j, vecOf g) ∧
      l1 g ≤ G ∧ Q.blocks.matrix.mulVec g = 0 ∧ inBox Q (z + lam • g) ∧
      ∀ g' : LocalCol K n → ℤ, l1 g' ≤ G → Q.blocks.matrix.mulVec g' = 0 →
        inBox Q (z + lam • g') → ∑ j, Q.c j * g j ≤ ∑ j, Q.c j * g' j
end FourBlockIP350.NF


