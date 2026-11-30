-- Prove2me | Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
-- name    : Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:21:09.26371+00:00
-- url     : https://prove2.me/theorems/c40d9932-553b-4e9d-952b-eb821bfd670e
-- title:
--   Nabla Round Free Holds
-- statement:
--   Definitions and structural lemmas for Nabla Round Free Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaRoundFreeHolds.lean

import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Dual
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end Dual
section Tensor
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}
def rdSq (lam : DomWeight n) (g : GL (Fin n) K) :
    MvPolynomial (Fin n × Fin n) K →ₗ[K] MvPolynomial (Fin n × Fin n) K :=
  detPow K n g lam.detShift • (Formalism.GradedWeylDivisibility.rowAct K (n := n) (g : Matrix (Fin n) (Fin n) K)ᵀ).toLinearMap
end Tensor
end Formalism.L2.DIV


