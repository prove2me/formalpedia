-- Prove2me | Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
-- name    : Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:53:15.502688+00:00
-- url     : https://prove2.me/theorems/62efb9ea-3c61-563a-85ac-de7ae63b92ff
-- title:
--   Block Vandermonde Forms
-- statement:
--   Definitions and structural lemmas for Block Vandermonde Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/BlockVandermondeForms.lean

import Definitions.hex_4b.hex_18.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_FlagIntegralKillsPowerSums
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
namespace Formalism.L2.Geo
namespace BlockVandermondeForms
open Formalism.ShimuraLimitIdentity (Pol psumAt)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
def dS (τ : Ψ) (S : Finset (Fin N)) : Derivation ℝ (Pol Ψ N) (Pol Ψ N) := ∑ i ∈ S, pderiv (τ, i)
end BlockVandermondeForms
open BlockVandermondeForms
namespace BlockVandermondeForms
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
end BlockVandermondeForms
end Formalism.L2.Geo


