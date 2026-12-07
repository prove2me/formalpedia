-- Prove2me | Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:38.703475+00:00
-- url     : https://prove2.me/theorems/17194fdd-0503-50d2-8742-97ff7fe843c9
-- title:
--   Tate Integral Formula
-- statement:
--   Definitions and structural lemmas for Tate Integral Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.CompanionTheory.TateRes
namespace GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]
def Phi (f : IdeleGroup F → ℝ≥0∞) (a : IdeleGroup F) : ℝ≥0∞ := ENNReal.ofReal (md a) * th f a
end GlobalTheory.CompanionTheory.TateRes


