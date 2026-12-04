-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.rowS_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:54:15.628561+00:00
-- url     : https://prove2.me/submissions/f944534c-f9b0-4f70-a7c5-a3ff74056524

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_3e.hex_3d.Thm_Formalism_L2_SG_LoopsCut_rho_le_cube
import Theorems.hex_be.hex_20.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_degRow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.LoopsCut
theorem _root_.solution (C : ℝ) (k r f s : ℕ) (b g v Gc ρ : ℝ) (Xi : ℕ → ℝ) (hρ : 1 ≤ ρ)
    (h0 : 0 ≤ Formalism.HermitianLatticeCounting.LatticeSumBounds.ndRow C k (2 * r + 2) f s b g v Gc Xi) :
    rowS C k r f s b g v (ρ * Gc) Xi ≤ ρ ^ 3 * rowS C k r f s b g v Gc Xi := by
  have e1 : Formalism.HermitianLatticeCounting.LatticeSumBounds.ndRow C k (2 * r + 2) f s b g v (ρ * Gc) Xi =
      ρ * Formalism.HermitianLatticeCounting.LatticeSumBounds.ndRow C k (2 * r + 2) f s b g v Gc Xi := by
    unfold Formalism.HermitianLatticeCounting.LatticeSumBounds.ndRow
    ring
  have e2 : Formalism.HermitianLatticeCounting.LatticeSumBounds.degRow C k (2 * r + 2) f s b g v (ρ * Gc) Xi =
      ρ * Formalism.HermitianLatticeCounting.LatticeSumBounds.degRow C k (2 * r + 2) f s b g v Gc Xi := by
    unfold Formalism.HermitianLatticeCounting.LatticeSumBounds.degRow
    ring
  have h3 := mul_le_mul_of_nonneg_right (rho_le_cube hρ) h0
  unfold rowS
  rw [e1, e2]
  nlinarith [h3]
end Formalism.L2.SG.LoopsCut
