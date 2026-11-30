-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.A5x5.dl_mul
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:53:42.648312+00:00
-- url     : https://prove2.me/submissions/2b54dbe1-e76a-4fde-94c2-665d625bc955

import Definitions.hex_ab.hex_83.Def_Formalism_HermitianCurvature_BlockKernelPropertiesOfSteps
import Definitions.hex_82.hex_b1.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LowUniMulVecELast
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Theorems.hex_de.hex_5c.Thm_Formalism_FourierDecayAlt_P_A5x5_gi_map
import Theorems.hex_82.hex_98.Thm_Formalism_FourierDecayAlt_P_A5x5_gi_trans
import Theorems.hex_c1.hex_49.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_injective
import Theorems.hex_1f.hex_8b.Thm_Formalism_FourierDecayAlt_P_A5x5_map_mv_mul
import Theorems.hex_d5.hex_f4.Thm_Formalism_FourierDecayAlt_P_A5x5_lat_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.A5x5
variable {K : Type} [CommRing K] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {R : Subring K}
variable [TopologicalSpace K] [IsTopologicalRing K]
namespace Formalism.FourierDecayAlt.P.A5x5
theorem _root_.solution (hL : Lat (LL R ι)) {M N : Matrix ι ι K} (hM : IsUnit M.det) (hN : IsUnit N.det) :
    dl R (M * N) = dl R M * dl R N := by
  unfold dl
  rw [map_mv_mul, ← gi_trans (lat_map hM (lat_map hN hL)) (lat_map hM hL) hL,
    gi_map (mv_injective hM), mul_comm]
end Formalism.FourierDecayAlt.P.A5x5
