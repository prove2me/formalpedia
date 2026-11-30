-- Prove2me | Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:05:32.263509+00:00
-- url     : https://prove2.me/theorems/06f8e385-6d61-522d-a4ed-1aca05d36427
-- title:
--   Matrix Form Diag Blocks Block Embed
-- statement:
--   Definitions and structural lemmas for Matrix Form Diag Blocks Block Embed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MatrixFormDiagBlocksBlockEmbed.lean

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_05.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_QuadraticSemicharactersOfProductThetaMem
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one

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
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom slice)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le normZ_one)
namespace GramFrameLatticeLemmas
def emb {n : Type} (b : Fin 4) (v : n → ℂ) : Fin 4 × n → ℂ := fun w => if w.1 = b then v w.2 else 0
end GramFrameLatticeLemmas
open GramFrameLatticeLemmas
end Formalism.L2.Th1.GD


