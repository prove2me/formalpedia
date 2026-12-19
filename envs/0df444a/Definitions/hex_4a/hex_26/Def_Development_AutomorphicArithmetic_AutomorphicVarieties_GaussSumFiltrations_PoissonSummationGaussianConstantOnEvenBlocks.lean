-- Prove2me | Definitions.hex_4a.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_PoissonSummationGaussianConstantOnEvenBlocks
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_PoissonSummationGaussianConstantOnEvenBlocks
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T13:27:40.499729+00:00
-- url     : https://prove2.me/theorems/4a2617ab-2602-5de4-b943-bd1745d56e81
-- title:
--   Poisson Summation Gaussian Constant On Even Blocks
-- statement:
--   Definitions and structural lemmas for Poisson Summation Gaussian Constant On Even Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/PoissonSummationGaussianConstantOnEvenBlocks.lean

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_a6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsEqTransposeMulDiagonalMul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex
open scoped Real
namespace GlobalTheory.HilbertThetaSeries
section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end General
end GlobalTheory.HilbertThetaSeries
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix


