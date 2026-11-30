-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.brS_yv_yv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:27:08.797249+00:00
-- url     : https://prove2.me/submissions/fdd2ec76-f785-41d5-8ab3-25d5124c5d0b

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_9e.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairingOmegaPrimeZ
import Theorems.hex_7a.hex_98.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_add_left
import Theorems.hex_8d.hex_2c.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_smul_left
import Theorems.hex_02.hex_47.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_add_right
import Theorems.hex_bb.hex_b9.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_smul_right
import Theorems.hex_e0.hex_1b.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_swap
import Theorems.hex_18.hex_3d.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_pairing_omegaPrime_z
import Theorems.hex_62.hex_1f.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_brS_omp_omp
import Theorems.hex_e8.hex_0c.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_pairing_yVector_z

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
open Formalism.MainNotions.S Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable (F : FlagG S r T) (F' : FlagG S r T')
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution (hT : star T = T) : brS S (yv F F') (yv F F') = T * Gflag F F' := by
  have hz : brS S F.z (yv F F') = 0 := by rw [brS_swap, pairing_yVector_z, star_zero]
  have ho : brS S (omp F F') (yv F F') = T * brS S (omp F F') (omp F F') + star (Dl F F' (r + 1)) * Dl F F' (r + 1) := by
    unfold yv
    rw [brS_add_right, brS_smul_right, brS_smul_right, pairing_omegaPrime_z, hT]
  conv_lhs => rw [show yv F F' = T • omp F F' + Dl F F' (r + 1) • F.z from rfl]
  rw [brS_add_left, brS_smul_left, brS_smul_left, ← show yv F F' = T • omp F F' + Dl F F' (r + 1) • F.z from rfl, hz, ho, brS_omp_omp]
  unfold Gflag
  ring
end Formalism.L2.SG.NGCut.NormalVectorPairings
