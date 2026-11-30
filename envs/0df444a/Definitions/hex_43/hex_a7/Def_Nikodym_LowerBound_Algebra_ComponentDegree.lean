-- Prove2me | Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
-- name    : Nikodym_LowerBound_Algebra_ComponentDegree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:33:23.61473+00:00
-- url     : https://prove2.me/theorems/43a7f6d8-12b5-4da5-ad32-6c27726d25fb
-- title:
--   Component Degree
-- statement:
--   Definitions and structural lemmas for Component Degree, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
section Growth
open scoped Classical in
/-- Blueprint B02(ii): the finite set of classes in `P ⧸ J` of the products `y ^ α * X ^ β`
(`y ^ α := aeval y (monomial α 1)`) with `|β| < r` and `|α| + |β| = t`. For linear forms `y` with
`𝔪 ^ r ≤ J ⊔ (y)` these span the degree-`t` part of `P ⧸ J` (`mk_mem_span_normalizationGens`). -/
noncomputable def normalizationGens (J : Ideal (MvPolynomial (Fin N) K)) {s : ℕ}
    (y : Fin s → MvPolynomial (Fin N) K) (r t : ℕ) : Finset (MvPolynomial (Fin N) K ⧸ J) :=
  ((exponentsLE N t).filter fun β ↦ β.degree < r).biUnion fun β ↦
    ((Finset.univ : Finset (Fin s)).finsuppAntidiag (t - β.degree)).image
      fun α : Fin s →₀ ℕ ↦ Ideal.Quotient.mk J (aeval y (monomial α (1 : K)) * monomial β 1)
end Growth
section Correction
end Correction
section Main
end Main
end Nikodym.LowerBound


