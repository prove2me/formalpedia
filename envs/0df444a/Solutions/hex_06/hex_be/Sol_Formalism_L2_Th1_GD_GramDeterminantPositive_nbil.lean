-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramDeterminantPositive.nbil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:57.599788+00:00
-- url     : https://prove2.me/submissions/e20dbf64-12c9-4491-a049-a149c45bfcbc

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Theorems.hex_8c.hex_41.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_nsum
import Theorems.hex_9d.hex_e0.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_nmul
import Theorems.hex_6e.hex_14.Thm_Formalism_L2_Th1_A_Q2_nmul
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le)
open Formalism.L2.Th1.GD.GramDeterminantPositive
open GramFrameLatticeLemmas
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace Formalism.L2.Th1.GD.GramDeterminantPositive
theorem _root_.solution {J : Type} [Fintype J] {q : J → J → K} {X Y : J → K} (hq : ∀ j k, ‖q j k‖ ≤ 1) (hX : ∀ j, ‖X j‖ ≤ 1)
    (hY : ∀ j, ‖Y j‖ ≤ 1) : ‖∑ j, ∑ k, X j * q j k * Y k‖ ≤ 1 := by
  exact nsum _ _ fun j _ => nsum _ _ fun k _ => nmul (nmul (hX j) (hq j k)) (hY k)
end Formalism.L2.Th1.GD.GramDeterminantPositive
