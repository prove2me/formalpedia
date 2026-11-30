-- Prove2me | Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:26:42.338912+00:00
-- url     : https://prove2.me/theorems/a33d0a42-8feb-5346-9a0f-5a0397f966c5
-- title:
--   Strong Approximation Unitary Congruence
-- statement:
--   Definitions and structural lemmas for Strong Approximation Unitary Congruence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/StrongApproximationUnitaryCongruence.lean

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.UnApprox
open Filter Topology IsDedekindDomain
noncomputable section
section Algebra
variable {K : Type} [Field K] {r : ℕ}
def cay (S : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin r) K := (1 + S)⁻¹ * (1 - S)
variable [StarRing K]
def skew (G S : Matrix (Fin r) (Fin r) K) (e : K) : Matrix (Fin r) (Fin r) K :=
  e • S - star e • (G * Sᴴ * G⁻¹)
def near (G A : Matrix (Fin r) (Fin r) K) (e : K) : Matrix (Fin r) (Fin r) K :=
  if (1 + skew G (cay A) e).det = 0 then 1 else cay (skew G (cay A) e)
end Algebra
section Arith
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
end Arith
end
end GlobalTheory.UnApprox


