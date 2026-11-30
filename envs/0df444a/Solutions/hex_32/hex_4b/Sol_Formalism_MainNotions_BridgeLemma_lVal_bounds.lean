-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lVal_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:31:41.012241+00:00
-- url     : https://prove2.me/submissions/7a965acb-d74b-439b-aa1b-f6564e0c7a5e

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Theorems.hex_d4.hex_45.Thm_Formalism_HermitianLatticeCounting_P_one_le_zetaSeries
import Theorems.hex_9e.hex_f9.Thm_Formalism_MainNotions_StandardLattice_lVal_pos
import Theorems.hex_7e.hex_ab.Thm_Formalism_MainNotions_StandardLattice_massIdentity_holds
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (j : ℕ) (hj : 3 ≤ j) :
    ((Formalism.HermitianLatticeCounting.LatticeSumBounds.zetaR j) ^ D.R.f)⁻¹ ≤ Formalism.HermitianLatticesTheory.lValEta D.host.E j ∧
      Formalism.HermitianLatticesTheory.lValEta D.host.E j ≤ (Formalism.HermitianLatticeCounting.LatticeSumBounds.zetaR j) ^ D.R.f := by
  have hpos := Formalism.MainNotions.StandardLattice.lVal_pos D j (by omega)
  have hb : |Real.log (Formalism.HermitianLatticesTheory.lValEta D.host.E j)| ≤ (D.R.f : ℝ) * Real.log (Formalism.HermitianLatticeCounting.LatticeSumBounds.zetaR j) :=
    Formalism.MainNotions.StandardLattice.massIdentity_holds D j (by omega)
  have hz : 1 ≤ Formalism.HermitianLatticeCounting.LatticeSumBounds.zetaR j := Formalism.HermitianLatticeCounting.P.one_le_zetaSeries j (by omega)
  have hz0 : 0 < Formalism.HermitianLatticeCounting.LatticeSumBounds.zetaR j := by linarith
  have e : (D.R.f : ℝ) * Real.log (Formalism.HermitianLatticeCounting.LatticeSumBounds.zetaR j) = Real.log (Formalism.HermitianLatticeCounting.LatticeSumBounds.zetaR j ^ D.R.f) := by
    rw [Real.log_pow]
  rw [e, abs_le] at hb
  constructor
  · rw [← Real.log_le_log_iff (inv_pos.2 (pow_pos hz0 _)) hpos, Real.log_inv]; exact hb.1
  · rw [← Real.log_le_log_iff hpos (pow_pos hz0 _)]; exact hb.2
end Formalism.MainNotions.BridgeLemma
