-- Prove2me | Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
-- name    : GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T22:07:12.901694+00:00
-- url     : https://prove2.me/theorems/da0bf162-d223-50ef-abee-29577423a35d
-- title:
--   Adelic Char Pair Torus Pt Single
-- statement:
--   Definitions and structural lemmas for Adelic Char Pair Torus Pt Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean

import Mathlib
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform Real
namespace GroundTheory.Automorphic
noncomputable section
namespace FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
def tau (ξ : ι → K) (p : ι × BIdx K) : ℝ := (Algebra.trace ℚ K (ξ p.1 * integralBasis K p.2) : ℝ)
end FourierWhittaker
end
end GroundTheory.Automorphic


