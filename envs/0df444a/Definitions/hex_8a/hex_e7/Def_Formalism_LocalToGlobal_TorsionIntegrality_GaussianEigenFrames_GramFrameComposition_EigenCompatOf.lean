-- Prove2me | Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:13:55.117944+00:00
-- url     : https://prove2.me/theorems/8ae79d6e-6930-55ea-9872-c38e2d33957c
-- title:
--   Eigen Compat Of
-- statement:
--   Definitions and structural lemmas for Eigen Compat Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/EigenCompatOf.lean

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le)
namespace GramDeterminantPositive
open GramFrameLatticeLemmas
section Norm
variable {K : Type} [NormedField K] [IsUltrametricDist K]
end Norm
def cf {K : Type} [Field K] (ι : ℂ ≃+* K) (L : PeriodPair) {n : Type} [Fintype n] (h : Matrix n n ℂ) (y : n → ℂ) (i : n) : K :=
  ι (((Formalism.L2.Th1.F.area L : ℝ) : ℂ) * ∑ i', h i i' * conj (y i'))
end GramDeterminantPositive
open GramDeterminantPositive
end Formalism.L2.Th1.GD


